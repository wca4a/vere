/// @file

#include "jets/k.h"
#include "jets/q.h"
#include "jets/w.h"

#include "noun.h"

#include "wasm3.h"
#include "m3_env.h"

// #define URWASM_SUBROAD
#define URWASM_STATEFUL

#define ONCE_CTX            63
#define RUN_CTX             7

#define AX_RUNNABLE         374
#define AX_ARROWS           1502

#define AX_CALL             20
#define AX_MEMREAD          383
#define AX_MEMWRITE         94
#define AX_CALL_EXT         375
#define AX_GLOBAL_SET       4
#define AX_GLOBAL_GET       22
#define AX_MEM_SIZE         186
#define AX_MEM_GROW         381
#define AX_GET_ACC          374
#define AX_SET_ACC          92
#define AX_GET_ALL_GLOB     43
#define AX_SET_ALL_GLOB     380

#define AX_TRY              43
#define AX_CATCH            4
#define AX_RETURN           20
#define AX_FAIL             47

#define ARROW_CTX           511
#define MONAD_CTX           127

#define arr_sam             62
#define arr_sam_2           124
#define arr_sam_3           125
#define arr_sam_6           250
#define arr_sam_7           251

#define seed_module         2
#define seed_past           6
#define seed_shop           14
#define seed_import         15

#define uw__lia             c3_s3('l', 'i', 'a')

#define uw_lia_run_version  1

#define ERR(string)         ("\r\n\033[31m>>> " string "\033[0m\r\n")
#define WUT(string)         ("\r\n\033[33m>>  " string "\033[0m\r\n")
#define DBG(string)         ("\r\n" string "\r\n")

#define KICK1(TRAP)         uw_kick_nock(TRAP, 2)
#define KICK2(TRAP)         KICK1(KICK1(TRAP))

// [a b c d e f g h]
static inline u3_noun
uw_octo(u3_noun a,
  u3_noun b,
  u3_noun c,
  u3_noun d,
  u3_noun e,
  u3_noun f,
  u3_noun g,
  u3_noun h)
{
  return u3nc(a, u3nq(b, c, d, u3nq(e, f, g, h)));
}

// kick by nock. axe RETAINED (ignore if direct)
static u3_noun
uw_kick_nock(u3_noun cor, u3_noun axe)
{
  u3_noun fol = u3x_at(axe, cor);
  return u3n_nock_on(cor, u3k(fol));
}

// slam by nock
static u3_noun
uw_slam_nock(u3_noun gat, u3_noun sam)
{
  u3_noun cor = u3nc(u3k(u3h(gat)), u3nc(sam, u3k(u3t(u3t(gat)))));
  u3z(gat);
  return uw_kick_nock(cor, 2);
}

#define UW_CHUNKS  40

// memory arena with exponential growth
typedef struct {
  c3_h      siz_h;  // size in bytes
  c3_y      pad_y;  // alignment padding
  c3_t      ini_t;  // already initialized
  u3i_slab  sab_u;  // associated slab
  c3_y*     buf_y;  // allocated buffer
  c3_y*     nex_y;  // next allocation
  c3_y*     end_y;  // end of arena
  jmp_buf*  esc_u;  // escape buffer
  c3_t      laz_t;  // lazy code arena: spill into extra chunks, never escape
  c3_w      chk_w;  // number of extra chunks
  c3_d      tot_d;  // bytes handed out, extra chunks included
  c3_t      hot_t;  // the buffer belongs to a live instance (uw_hot), not to us
  c3_d      com_d;  // live instance: bytes of the buffer made usable so far
  void*     chk_u[UW_CHUNKS];  // extra chunks
} uw_arena;

// Struct/array allocation: [len_d cap_d data]
// BoxArena->esc_u MUST be initialized by the caller to handle OOM
//
static uw_arena* BoxArena;

// Code page allocation: simple bump allocator for non-growing objects,
// i.e. code pages
// save allocation length for realloc
// CodeArena->esc_u MUST be initialized by the caller to handle OOM
//
static uw_arena* CodeArena;

static u3_noun
uw_slam_check(u3_noun gat, u3_noun sam, c3_t is_stateful)
{
  u3_noun bat = u3k(u3h(gat));
  u3_noun cor = u3nc(u3k(bat), u3nc(sam, u3k(u3t(u3t(gat)))));
  u3z(gat);
  u3_noun pro;
  M3GlobalSettable stash_u;

  //  any unconstrained nock computation is a potential urwasm reentry:
  //  save the pointers before that, restore after
  //
  uw_arena* box_arena_stash = BoxArena;
  uw_arena* code_arena_stash = CodeArena;
  m3_StashSettable(&stash_u);

  if (!is_stateful)
  {
    pro = u3n_nock_on(cor, bat);
  }
  else
  {
    u3_noun tag, ton = u3n_nock_an(cor, bat);
    if ( c3n == u3r_cell(ton, &tag, &pro) ) return u3m_bail(c3__fail);

    switch ( tag ) {
      case 0: {
        u3k(pro);
        u3z(ton);
      } break;

      case 2:  return u3m_bail(c3__exit);
      default: return u3m_bail(c3__fail);
    }
  }

  BoxArena = box_arena_stash;
  CodeArena = code_arena_stash;
  m3_RestoreSettable(&stash_u);

  return pro;
}

static inline void
_push_list(u3_noun som, u3_noun *lit)
{
  if (u3_none == *lit)
  {
    u3z(som);
  }
  else
  {
    *lit = u3nc(som, *lit);
  }
}

static inline u3_weak
_pop_list(u3_weak *lit)
{
  if (u3_none == *lit)
  {
    return u3_none;
  }
  u3_noun hed, tel;
  if (c3n == u3r_cell(*lit, &hed, &tel))
  {
    return u3m_bail(c3__fail);
  }
  u3k(hed);
  u3k(tel);
  u3z(*lit);
  *lit = tel;
  return hed;
}

static const M3Result UrwasmArrowExit = "An imported arrow returned %2";

static const c3_m uw_run_m = uw__lia + c3__run + uw_lia_run_version;

static_assert(
  (c3y == u3a_is_cat(uw_run_m)),
  "u3we_run key tag must be a direct atom"
);

//  memo tag for states suspended with lazily compiled code. these carry
//  extra data and are kept apart from uw_run_m, so that a runtime that
//  predates them never sees one: it misses and recomputes from the seed
static const c3_m uw_ord_m = c3_s4('u','w','o','0');

//  memo tag for the per-context match data
static const c3_m uw_mat_m = c3_s4('u','w','m','0');

//  code arena size that the lazy calls of a module needed so far, by module
//  mug. a performance hint only, any value here is safe.
static struct { c3_w mug_w; c3_h siz_h; } _uw_code_u[256];

#define UW_CODE_MIN  ((c3_h)1 << 20)
#define UW_CODE_MAX  ((c3_h)1 << 30)

//  smallest power of two that holds byt_d, within [UW_CODE_MIN UW_CODE_MAX]
static c3_h
_uw_code_size(c3_d byt_d)
{
  c3_h siz_h = UW_CODE_MIN;
  while ( (siz_h < byt_d) && (siz_h < UW_CODE_MAX) )
  {
    siz_h <<= 1;
  }
  return siz_h;
}

//  length without whole trailing zero pages (u3i_bytes strips the rest)
static c3_w
_uw_trim(const c3_y* buf_y, c3_w len_w)
{
  static const c3_y zer_y[4096];
  while ( (len_w >= 4096) && (0 == memcmp(buf_y + len_w - 4096, zer_y, 4096)) )
  {
    len_w -= 4096;
  }
  return len_w;
}

typedef struct {
  u3_noun call_bat;
  u3_noun memread_bat;
  u3_noun memwrite_bat;
  u3_noun call_ext_bat;
  u3_noun try_bat;
  u3_noun catch_bat;
  u3_noun return_bat;
  u3_noun fail_bat;
  u3_noun global_set_bat;
  u3_noun global_get_bat;
  u3_noun mem_grow_bat;
  u3_noun mem_size_bat;
  u3_noun get_acc_bat;
  u3_noun set_acc_bat;
  u3_noun get_all_glob_bat;
  u3_noun set_all_glob_bat;
//
  u3_noun call_ctx;
  u3_noun memread_ctx;
  u3_noun memwrite_ctx;
  u3_noun global_set_ctx;
  u3_noun global_get_ctx;
  u3_noun mem_grow_ctx;
  u3_noun mem_size_ctx;
  u3_noun get_all_glob_ctx;
  u3_noun set_all_glob_ctx;
} match_data_struct;

#define UW_MATCH_LEN  25

static_assert(
  (UW_MATCH_LEN * sizeof(u3_noun) == sizeof(match_data_struct)),
  "UW_MATCH_FIELDS must list every field of match_data_struct"
);

//  the fields of a match_data_struct in order, for packing and unpacking
#define UW_MATCH_FIELDS(m)                                                   \
  { &(m)->call_bat, &(m)->memread_bat, &(m)->memwrite_bat,                   \
    &(m)->call_ext_bat, &(m)->try_bat, &(m)->catch_bat, &(m)->return_bat,    \
    &(m)->fail_bat, &(m)->global_set_bat, &(m)->global_get_bat,              \
    &(m)->mem_grow_bat, &(m)->mem_size_bat, &(m)->get_acc_bat,               \
    &(m)->set_acc_bat, &(m)->get_all_glob_bat, &(m)->set_all_glob_bat,       \
    &(m)->call_ctx, &(m)->memread_ctx, &(m)->memwrite_ctx,                   \
    &(m)->global_set_ctx, &(m)->global_get_ctx, &(m)->mem_grow_ctx,          \
    &(m)->mem_size_ctx, &(m)->get_all_glob_ctx, &(m)->set_all_glob_ctx }

typedef struct {
  IM3Module wasm_module;    // p
  u3_noun lia_shop;         // q,   transferred
  u3_noun acc;              // p.r, transferred
  u3_noun map;              // q.r, retained
  match_data_struct* match;
  u3_noun arrow_yil;        // transferred
  u3_noun susp_list;        // transferred
  u3_noun resolution;       // resolved %1 block, transferred
  uw_arena box_arena;
  uw_arena code_arena;
  u3_noun yil_previous;     // transferred
  u3_noun queue;            // transferred
  c3_t is_stateful;
  c3_t laz_t;               // code is compiled on first call, not up front
  c3_t rec_t;               // record the order functions are compiled in
  c3_h* ord_h;              // that order, as function indices
  c3_h orn_h;               // number of entries
  c3_h orc_h;               // capacity
  c3_t ork_t;               // the state was loaded from the uw_ord_m cache
  c3_t cas_t;               // running inside +mice (u3a_flag_cash)
  void* hot_v;              // the live instance (uw_hot) this state is in, or NULL
} lia_state;

typedef enum {
  west_call,
  west_call_ext,
  west_try,
  west_catch_try,
  west_catch_err,
  west_link_wasm,
} wasm3_ext_suspend_tag;

typedef enum {
  lst_call      = 0,
  // lst_call_ext  = 1,  // not necessary
  lst_try       = 2,
  lst_catch_try = 3,
  lst_catch_err = 4,
  lst_link_wasm = 5,
} lia_suspend_tag;

static void
_uw_arena_init_size(uw_arena* ren_u, c3_h siz_h)
{
  ren_u->siz_h = siz_h;
  ren_u->laz_t = 0;
  ren_u->chk_w = 0;
  ren_u->tot_d = 0;
  ren_u->hot_t = 0;
  ren_u->com_d = 0;
  u3i_slab_init(&ren_u->sab_u, 3, siz_h + 12);  // size + max padding
  ren_u->buf_y = ren_u->nex_y = c3_align(ren_u->sab_u.buf_y, 16, C3_ALGHI);
  ren_u->end_y = ren_u->buf_y + ren_u->siz_h;
  c3_y pad_y = ren_u->buf_y - ren_u->sab_u.buf_y;
  if (pad_y > 12)
  {
    u3m_bail(c3__fail);
  }
  ren_u->pad_y = pad_y;
  ren_u->ini_t = 1;
}

//  an arena over a buffer that a live instance owns and frees
static void
_uw_arena_init_heap(uw_arena* ren_u, c3_y* buf_y, c3_h siz_h)
{
  ren_u->siz_h = siz_h;
  ren_u->laz_t = 0;
  ren_u->chk_w = 0;
  ren_u->tot_d = 0;
  ren_u->hot_t = 1;
  ren_u->com_d = 0;
  ren_u->pad_y = 0;
  ren_u->buf_y = ren_u->nex_y = buf_y;
  ren_u->end_y = buf_y + siz_h;
  ren_u->ini_t = 1;
}

static void
_uw_arena_init(uw_arena* ren_u)
{
  _uw_arena_init_size(ren_u, (c3_h)1 << 23);
}

static void
_uw_arena_grow(uw_arena* ren_u)
{
  if (!ren_u->ini_t)
  {
    u3m_bail(c3__fail);
  }
  c3_h new_h = ren_u->siz_h * 2;
  if (new_h / 2 != ren_u->siz_h)
  {
    u3m_bail(c3__fail);
  }
  ren_u->siz_h = new_h;

  u3i_slab_free(&ren_u->sab_u);

  u3i_slab_init(&ren_u->sab_u, 3, new_h + 12);  // size + max padding
  ren_u->buf_y = ren_u->nex_y = c3_align(ren_u->sab_u.buf_y, 16, C3_ALGHI);
  ren_u->end_y = ren_u->nex_y + new_h;
  ren_u->tot_d = 0;
  c3_y pad_y = ren_u->nex_y - ren_u->sab_u.buf_y;
  if (pad_y > 12)
  {
    u3m_bail(c3__fail);
  }
  ren_u->pad_y = pad_y;
}

static void
_uw_arena_reset(uw_arena* ren_u)
{
  if (!ren_u->ini_t)
  {
    u3m_bail(c3__fail);
  }
  ren_u->nex_y = ren_u->buf_y;
  ren_u->tot_d = 0;
  memset(ren_u->buf_y, 0, (size_t)ren_u->siz_h);
}

static void
_uw_arena_free(uw_arena* ren_u)
{
  if (!ren_u->ini_t)
  {
    u3m_bail(c3__fail);
  }
  if ( ren_u->hot_t )
  {
    ren_u->ini_t = 0;
    return;
  }
  u3i_slab_free(&ren_u->sab_u);
  for (c3_w i = 0; i < ren_u->chk_w; i++)
  {
    u3a_free(ren_u->chk_u[i]);
  }
  ren_u->chk_w = 0;
  ren_u->laz_t = 0;
  ren_u->ini_t = 0;
}

//  LIVE INSTANCES
//
//  Loading a saved state costs a copy of its structs and its memory, a
//  relink of its imports and a recompile of whatever it runs. So after a
//  call the instance is kept alive, outside the loom, for the next call to
//  pick up where this one left off.
//
//  This is an accelerator and nothing else. Every call still saves the
//  full state in the memo cache exactly as before, and that saved state
//  stays the only source of truth: a live instance is used only when the
//  saved state for the seed being run says it is that instance, as it was
//  left. The link is a random id written after the struct image in the
//  saved state (where a runtime without this reads nothing) and held by the
//  instance. A new id is made on every save, and an instance has no id
//  while a call is running on it. So whatever else happens (the event is
//  rolled back, a call bails halfway, the process restarts, the cache is
//  trimmed) the ids stop matching, and the state is loaded from the cache
//  the ordinary way.
//
#ifndef U3_OS_windows
#  include <pthread.h>
#  include <signal.h>
#  include <sys/mman.h>
#  include <unistd.h>
#  include "ent/ent.h"
#  define UW_HOT        8                     //  instances kept
//  address space reserved per instance, not memory used: as much wasm memory
//  as a module can have, and as much code as a code arena can describe
#  define UW_HOT_CODE   ((c3_h)0xfff00000)
#  define UW_HOT_MAP    (((size_t)1 << 32) + (1 << 16))
#  define UW_HOT_MEM    ((c3_d)1 << 28)       //  most wasm memory an instance may keep
#  define UW_HOT_ALL    ((c3_d)1 << 29)       //  most kept in total: structs, memory, code
//  the reservations start inaccessible and are opened up in steps of this
//  as they fill, so only what is used is committed memory (linux charges a
//  writable private mapping in full against its commit limit)
#  define UW_HOT_STEP   ((c3_d)1 << 20)
#  define UW_HOT_RUP(a)  (((c3_d)(a) + UW_HOT_STEP - 1) & ~(UW_HOT_STEP - 1))
//  slots: one more than are kept, so that there is always one to build an
//  instance in before it is known what has to make way for it
#  define UW_HOT_NUM    (UW_HOT + 1)
#else
#  define UW_HOT        0
#endif

//  u3m_trap() and u3m_escape() as manage.c has them, for catching a bail in
//  the road we are already in
#ifndef VERE64
#  define uw_trap(why)    ( 0 == ((why) = (u3_noun)_setjmp(u3R->esc.buf)) )
#  define uw_escape(how)  do { _longjmp(u3R->esc.buf, (how)); } while ( 0 )
#else
#  define uw_trap(why)    ( _setjmp(u3R->esc.buf) ? ((why) = u3R->esc.why_w, 0) : 1 )
#  define uw_escape(how)  do { u3R->esc.why_w = (how); _longjmp(u3R->esc.buf, 1); } while ( 0 )
#endif

typedef struct {
  c3_y       sat_y;         //  0 free, 1 ready, 2 a call is running on it,
                            //  3 being emptied
  c3_d       idh_d, idl_d;  //  id of the saved state this is the live form of
  c3_d       use_d;         //  last use, for eviction
  c3_y*      box_y;         //  struct arena (malloc)
  c3_h       box_h;
  c3_y*      cod_y;         //  code arena (mmap)
  void*      mem_v;         //  wasm memory, header first (mmap). never moves
  c3_d       mec_d;         //  bytes of it made usable so far
  void**     fun_v;         //  scratch: per-function pointers across a save
  c3_d       fun_d;         //  its size in bytes
  lia_state  sat_u;
} uw_hot;

#if UW_HOT
static uw_hot   _uw_hot_u[UW_HOT_NUM];
static uw_hot*  _uw_hot_cur;    //  instance whose wasm memory is being served
static c3_d     _uw_hot_seq_d;  //  ids and use stamps
static c3_d     _uw_hot_non_d;  //  per process

static c3_w      _uw_hot_hol_w;  //  depth of _uw_hot_hold()
static sigset_t  _uw_hot_old_s;  //  signal mask before it

//  the signals that abort an event (SIGINT, SIGTERM, SIGVTALRM: see
//  u3m_soft_top) longjmp out of whatever is running. hold them off while
//  the C heap is in use or a slot changes hands: a jump out of malloc() or
//  free() could leave the heap locked or broken, and one out of a half-done
//  change could leave a slot pointing at freed memory. a held signal
//  arrives at _uw_hot_move(). nothing in between may bail: a bail would
//  leave them held. holds nest.
//
//  the mask is this thread's alone. a signal sent to the process while it
//  is held may be delivered to another thread instead (the worker has
//  libuv's pool): the handlers in manage.c pass it back to this one, where
//  it waits like any other.
//
static void
_uw_hot_hold(void)
{
  if ( !_uw_hot_hol_w )
  {
    sigset_t set_s;
    sigemptyset(&set_s);
    sigaddset(&set_s, SIGINT);
    sigaddset(&set_s, SIGTERM);
    sigaddset(&set_s, SIGVTALRM);
    pthread_sigmask(SIG_BLOCK, &set_s, &_uw_hot_old_s);
  }
  _uw_hot_hol_w++;
}

static void
_uw_hot_move(void)
{
  if ( !--_uw_hot_hol_w )
  {
    pthread_sigmask(SIG_SETMASK, &_uw_hot_old_s, NULL);
  }
}

//  empty a slot. it is unmatchable from the first store on.
//
//  the hold does not stop a stack overflow, which also jumps out. so that
//  the instances dropped after such a jump (u3we_lia_reap) can finish the
//  job: a mapping is forgotten only once it is unmapped (unmapping it again
//  is harmless, and these are the big ones), while a heap block is
//  forgotten first (freeing it again is not harmless: better lost)
//
static void
_uw_hot_free(uw_hot* hot_u)
{
  void* ptr_v;
  _uw_hot_hold();
  hot_u->sat_y = 3;
  hot_u->idh_d = hot_u->idl_d = 0;
  if ( hot_u->cod_y )
  {
    munmap(hot_u->cod_y, UW_HOT_CODE);
    hot_u->cod_y = NULL;
  }
  hot_u->sat_u.code_arena.ini_t = 0;
  hot_u->sat_u.code_arena.com_d = 0;
  if ( hot_u->mem_v )
  {
    munmap(hot_u->mem_v, UW_HOT_MAP);
    hot_u->mem_v = NULL;
  }
  hot_u->mec_d = 0;
  ptr_v = hot_u->box_y;
  hot_u->box_y = NULL;
  hot_u->box_h = 0;
  if ( ptr_v ) free(ptr_v);
  ptr_v = hot_u->fun_v;
  hot_u->fun_v = NULL;
  hot_u->fun_d = 0;
  if ( ptr_v ) free(ptr_v);
  ptr_v = hot_u->sat_u.orc_h ? hot_u->sat_u.ord_h : NULL;
  hot_u->sat_u.ord_h = NULL;
  hot_u->sat_u.orn_h = hot_u->sat_u.orc_h = 0;
  hot_u->sat_u.rec_t = 0;
  if ( ptr_v ) free(ptr_v);
  hot_u->sat_y = 0;
  _uw_hot_move();
}

//  the ready instance with this id, if any
static uw_hot*
_uw_hot_find(c3_d idh_d, c3_d idl_d)
{
  if ( !idh_d ) return NULL;
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    uw_hot* hot_u = &_uw_hot_u[i];
    if ( (1 == hot_u->sat_y) && (hot_u->idh_d == idh_d) && (hot_u->idl_d == idl_d) )
    {
      return hot_u;
    }
  }
  return NULL;
}

//  bytes of wasm memory an instance has: what a module is limited by
static c3_d
_uw_hot_mem(uw_hot* hot_u)
{
  return hot_u->mem_v ? (c3_d)((M3MemoryHeader*)hot_u->mem_v)->length : 0;
}

//  bytes an instance holds: structs, wasm memory and code as far as they
//  were made usable (that, not what is in use, is what the system counts),
//  and what is kept per function
static c3_d
_uw_hot_size(uw_hot* hot_u)
{
  uw_arena* cod_u = &hot_u->sat_u.code_arena;
  return (c3_d)hot_u->box_h
       + hot_u->mec_d
       + ((cod_u->ini_t && cod_u->hot_t) ? cod_u->com_d : 0)
       + hot_u->fun_d
       + (c3_d)hot_u->sat_u.orc_h * sizeof(c3_h);
}

//  bytes held by the instances calls are running on (they cannot make way),
//  and how many there are, not counting not_u. a running instance belongs
//  to a call further up this stack: one a bail came out of was dropped by
//  that call, and one an aborted event left behind was dropped by
//  u3we_lia_reap()
static c3_d
_uw_hot_busy(uw_hot* not_u, c3_w* bus_w)
{
  c3_d bus_d = 0;
  *bus_w = 0;
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    uw_hot* hot_u = &_uw_hot_u[i];
    if ( (2 == hot_u->sat_y) && (hot_u != not_u) )
    {
      bus_d += _uw_hot_size(hot_u);
      (*bus_w)++;
    }
  }
  return bus_d;
}

//  the least recently used ready instance, if any
static uw_hot*
_uw_hot_old(void)
{
  uw_hot* old_u = NULL;
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    uw_hot* hot_u = &_uw_hot_u[i];
    if ( (1 == hot_u->sat_y) && (!old_u || (hot_u->use_d < old_u->use_d)) )
    {
      old_u = hot_u;
    }
  }
  return old_u;
}

//  an empty slot to build an instance of at least low_d bytes in, or NULL.
//  nothing makes way for it yet: that waits until it is known what the
//  instance takes (_uw_hot_fit)
static uw_hot*
_uw_hot_take(c3_d low_d)
{
  c3_w bus_w;
  if (  (low_d + _uw_hot_busy(NULL, &bus_w) > UW_HOT_ALL)
     || (bus_w >= UW_HOT) )
  {
    return NULL;
  }
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    if ( 0 == _uw_hot_u[i].sat_y ) return &_uw_hot_u[i];
  }
  return NULL;
}

//  drop the least recently used ready instances until what is kept fits
//  with ned_d bytes more: what hot_u (if not NULL) will hold instead of
//  what it holds now, or else what is about to be added somewhere
static void
_uw_hot_trim(uw_hot* hot_u, c3_d ned_d)
{
  while ( 1 )
  {
    c3_d all_d = ned_d;
    c3_w num_w = 0;
    for (c3_w i = 0; i < UW_HOT_NUM; i++)
    {
      uw_hot* her_u = &_uw_hot_u[i];
      if ( 0 == her_u->sat_y ) continue;
      num_w++;
      if ( her_u != hot_u ) all_d += _uw_hot_size(her_u);
    }
    uw_hot* old_u = _uw_hot_old();
    if ( ((all_d <= UW_HOT_ALL) && (num_w <= UW_HOT)) || !old_u ) return;
    _uw_hot_free(old_u);
  }
}

//  make way for hot_u, which a call is about to run on and which will hold
//  ned_d bytes, or say that it cannot be kept. the least recently used
//  ready instances go, but only if that is enough: nothing is dropped for
//  an instance that cannot be kept anyway
static c3_t
_uw_hot_fit(uw_hot* hot_u, c3_d ned_d)
{
  c3_w bus_w;
  if (  (ned_d + _uw_hot_busy(hot_u, &bus_w) > UW_HOT_ALL)
     || (bus_w >= UW_HOT) )
  {
    return 0;
  }
  _uw_hot_trim(hot_u, ned_d);
  return 1;
}

//  a reservation of len_i bytes of address space, or NULL. where there is
//  no room for it (a limit on the address space can be as tight as one
//  instance's worth), the reservations of the idle instances are the first
//  thing to give up: otherwise the first instance kept would be the only
//  one ever kept. (this is before it is known what the new instance takes,
//  so one that turns out not to fit has made another go for nothing: the
//  price of not leaving every other module on the ordinary path)
static void*
_uw_hot_map(size_t len_i)
{
  while ( 1 )
  {
    void* ptr_v = mmap(NULL, len_i, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if ( MAP_FAILED != ptr_v ) return ptr_v;
    uw_hot* old_u = _uw_hot_old();
    if ( !old_u ) return NULL;
    _uw_hot_free(old_u);
  }
}

//  the buffers of a new instance with a struct image of box_h bytes. each
//  is one fixed piece for the life of the instance, so no pointer into
//  them ever goes stale. on failure the slot is left empty.
static c3_t
_uw_hot_room(uw_hot* hot_u, c3_h box_h)
{
  _uw_hot_hold();
  hot_u->box_y = malloc(box_h ? box_h : 1);
  hot_u->box_h = box_h;
  hot_u->mec_d = 0;
  //  each only if the one before was had: a reservation can cost an idle
  //  instance its own, which is not to be spent on a slot already lost
  //
  hot_u->cod_y = hot_u->box_y ? _uw_hot_map(UW_HOT_CODE) : NULL;
  hot_u->mem_v = hot_u->cod_y ? _uw_hot_map(UW_HOT_MAP) : NULL;
  if ( !hot_u->box_y || !hot_u->cod_y || !hot_u->mem_v )
  {
    _uw_hot_free(hot_u);
    _uw_hot_move();
    return 0;
  }
  _uw_hot_move();
  return 1;
}

//  make the first len_d bytes of a reservation of max_d bytes at bas_y
//  usable, of which *com_d bytes already are.
//
//  the idle instances make way for the bytes added, before they are asked
//  for: a system that backs pages only as they are touched does not refuse
//  here, it kills the process later, so a refusal cannot be what is waited
//  for. the instance that grows is not refused on this account: how much
//  a module may use is not for the budget of what is kept to say, and
//  whether it is kept afterwards is decided when the call is over.
//
//  if the system does refuse, whatever the idle instances still hold is
//  the first thing to give up
static c3_t
_uw_hot_open(c3_y* bas_y, c3_d* com_d, c3_d len_d, c3_d max_d)
{
  if ( len_d <= *com_d ) return 1;
  if ( len_d > max_d ) return 0;
  c3_d new_d = c3_min(UW_HOT_RUP(len_d), max_d);
  _uw_hot_trim(NULL, new_d - *com_d);
  while ( 0 != mprotect(bas_y + *com_d, (size_t)(new_d - *com_d),
                        PROT_READ | PROT_WRITE) )
  {
    uw_hot* old_u = _uw_hot_old();
    if ( !old_u ) return 0;
    _uw_hot_free(old_u);
  }
  *com_d = new_d;
  return 1;
}

//  the reserved room is all the wasm memory a module can have, and all the
//  code an arena can describe, so these do not run out in practice. if the
//  system will not back what is used, that is the same as the loom running
//  out on the ordinary path: bail, rather than fail the wasm memory.grow
//
static void*
_uw_hot_calloc(size_t num_i, size_t len_i)
{
  size_t byt_i = num_i * len_i;
  if ( !_uw_hot_cur || (byt_i > UW_HOT_MAP) ) return NULL;
  if ( !_uw_hot_open(_uw_hot_cur->mem_v, &_uw_hot_cur->mec_d, byt_i, UW_HOT_MAP) )
  {
    u3m_bail(c3__meme);
  }
  memset(_uw_hot_cur->mem_v, 0, byt_i);
  return _uw_hot_cur->mem_v;
}

static void
_uw_hot_mfree(void* ptr_v)
{
}

//  wasm memory of the live instance grows in place
static void*
_uw_hot_realloc(void* ptr_v, size_t old_i, size_t new_i)
{
  if ( !_uw_hot_cur || (new_i > UW_HOT_MAP) ) return NULL;
  if ( !_uw_hot_open(_uw_hot_cur->mem_v, &_uw_hot_cur->mec_d, new_i, UW_HOT_MAP) )
  {
    u3m_bail(c3__meme);
  }
  if ( !ptr_v ) memset(_uw_hot_cur->mem_v, 0, new_i);
  return _uw_hot_cur->mem_v;
}
#endif

//  an event aborted by a signal (see u3m_soft_top) never comes back to the
//  calls it cut short, so nothing else would release the instances they
//  were running on: drop them. called after the jump out, when the signals
//  are no longer handled.
//
void
u3we_lia_reap(void)
{
#if UW_HOT
  //  an abort out of a hold (a stack overflow, say) restored the signal
  //  mask but not the count
  //
  _uw_hot_hol_w = 0;
  _uw_hot_cur = NULL;
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    if ( 1 != _uw_hot_u[i].sat_y )
    {
      _uw_hot_free(&_uw_hot_u[i]);
    }
  }
#endif
}

//  the persistent memo cache was emptied (memory pressure, |meld), and
//  with it every saved state a ready instance was the live form of: none
//  of them can be asked for again, so let go of what they hold
//
void
u3we_lia_wipe(void)
{
#if UW_HOT
  for (c3_w i = 0; i < UW_HOT_NUM; i++)
  {
    if ( 1 == _uw_hot_u[i].sat_y )
    {
      _uw_hot_free(&_uw_hot_u[i]);
    }
  }
#endif
}

//  wasm3 calls this at the start of every function compilation.
//  the layout of compiled code is a function of the order of compilation
//  alone (nothing else allocates from the code arena), so a lazily compiled
//  layout can be rebuilt later by compiling the same functions in the same
//  order. only runtimes loaded by _get_state carry a lia_state here.
//
static void
_uw_compile_hook(IM3Function fun_u, uint32_t idx_h)
{
  IM3Module   mod_u = fun_u->module;
  lia_state*  sat_u = (mod_u && mod_u->runtime) ? mod_u->runtime->userdata
                                                : NULL;
  if ( !sat_u || !sat_u->rec_t )
  {
    return;
  }
  if ( sat_u->orn_h == sat_u->orc_h )
  {
    c3_h  new_h = sat_u->orc_h ? (sat_u->orc_h * 2) : 256;
#if UW_HOT
    if ( sat_u->hot_v )
    {
      //  a live instance has room for every function from the start (see
      //  _get_state), and compiles each at most once. it gets here only if
      //  a compilation failed and is tried again
      //
      c3_h* old_u = sat_u->ord_h;
      c3_h* new_u;
      _uw_hot_hold();
      new_u = malloc((size_t)new_h * sizeof(c3_h));
      if ( new_u )
      {
        memcpy(new_u, old_u, (size_t)sat_u->orn_h * sizeof(c3_h));
        sat_u->ord_h = new_u;
        sat_u->orc_h = new_h;
        if ( old_u ) free(old_u);
      }
      _uw_hot_move();
      if ( !new_u )
      {
        u3m_bail(c3__meme);
      }
    }
    else
#endif
    {
      c3_h* new_u = u3a_malloc((c3_z)new_h * sizeof(c3_h));
      if ( sat_u->orn_h )
      {
        memcpy(new_u, sat_u->ord_h, (c3_z)sat_u->orn_h * sizeof(c3_h));
        u3a_free(sat_u->ord_h);
      }
      sat_u->ord_h = new_u;
      sat_u->orc_h = new_h;
    }
  }
  sat_u->ord_h[sat_u->orn_h++] = idx_h;
}

static void
_uw_order_free(lia_state* sat_u)
{
#if UW_HOT
  if ( sat_u->hot_v )
  {
    c3_h* ord_h = sat_u->orc_h ? sat_u->ord_h : NULL;
    _uw_hot_hold();
    sat_u->ord_h = NULL;
    sat_u->orn_h = sat_u->orc_h = 0;
    sat_u->rec_t = 0;
    if ( ord_h ) free(ord_h);
    _uw_hot_move();
    return;
  }
#endif
  if ( sat_u->orc_h )
  {
    u3a_free(sat_u->ord_h);
  }
  sat_u->ord_h = NULL;
  sat_u->orn_h = sat_u->orc_h = 0;
  sat_u->rec_t = 0;
}

static void*
_calloc_code(size_t num_i, size_t len_i)
{
  if (!CodeArena->ini_t)
  {
    u3m_bail(c3__fail);
  }

  void* lag_v = CodeArena->nex_y;
  
  size_t byt_i = num_i * len_i;
  if (byt_i / len_i != num_i)
  {
    u3m_bail(c3__fail);
  }

  if (byt_i >= UINT64_MAX - 16)
  {
    u3m_bail(c3__fail);
  }
  c3_d byt_d = byt_i + 16; // c3_d for length + alignment padding

  c3_y* nex_y = CodeArena->nex_y + byt_d;
  nex_y = c3_align(nex_y, 16, C3_ALGHI);
  
#if UW_HOT
  if (  CodeArena->hot_t && (nex_y < CodeArena->end_y)
     && !_uw_hot_open(CodeArena->buf_y, &CodeArena->com_d,
                      (c3_d)(nex_y - CodeArena->buf_y), CodeArena->siz_h) )
  { // the system will not back more of the reservation. while the instance
    // is being built (_get_state), the call can still go the ordinary way
    if ( CodeArena->esc_u )
    {
      _longjmp(*CodeArena->esc_u, c3__meme);
    }
    u3m_bail(c3__meme);
  }
#endif

  if (nex_y >= CodeArena->end_y)
  {
    if ( CodeArena->hot_t )
    { // a live instance's code never moves and never spills
      fprintf(stderr, ERR("code arena of a live instance is full"));
      u3m_bail(c3__fail);
    }
    if (!CodeArena->laz_t)
    { // OOM, jump out to increase the arena size and try again
      _longjmp(*CodeArena->esc_u, c3__code);
    }
    //  lazy mode: this code is discarded before the state is saved, so it
    //  does not have to be contiguous unless the call ends suspended (the
    //  caller checks for that). spill into a fresh chunk instead of moving
    //  the arena under running code.
    //
    if (CodeArena->chk_w >= UW_CHUNKS)
    {
      u3m_bail(c3__fail);
    }
    c3_d siz_d = (c3_d)1 << (20 + c3_min(CodeArena->chk_w, 8));
    if (siz_d < byt_d + 64)
    {
      siz_d = byt_d + 64;
    }
    c3_y* chk_y = u3a_calloc(1, siz_d);
    CodeArena->chk_u[CodeArena->chk_w++] = chk_y;
    lag_v = c3_align(chk_y, 16, C3_ALGHI);
    CodeArena->end_y = chk_y + siz_d;
    nex_y = c3_align((c3_y*)lag_v + byt_d, 16, C3_ALGHI);
  }

  *((c3_d*)lag_v) = byt_d - 16;  // corruption check
  *((c3_d*)lag_v + 1) = byt_d - 16;

  CodeArena->nex_y = nex_y;
  CodeArena->tot_d += byt_d + 16;
  return ((c3_d*)lag_v + 2);
}

static void*
_realloc_code(void* lag_v, size_t old_i, size_t new_i)
{
  if (!CodeArena->ini_t)
  {
    u3m_bail(c3__fail);
  }
  if (!lag_v)
  {
    return _calloc_code(new_i, 1);
  }
  c3_d old1_d = *((c3_d*)lag_v - 1);
  c3_d old2_d = *((c3_d*)lag_v - 2);
  if (old1_d != old2_d)
  {
    u3m_bail(c3__fail);
  }
  if (new_i >= UINT64_MAX)
  {
    u3m_bail(c3__fail);
  }
  c3_d len_d = new_i;
  void* new_v = _calloc_code(len_d, 1);
  memcpy(new_v, lag_v, c3_min(len_d, old1_d));

  return new_v;
}

static void
_free_code(void* lag_v)
{
  if (!CodeArena->ini_t)
  {
    u3m_bail(c3__fail);
  }
  // noop
}

//  allocate with capacity
//  the allocated buffer 
static void*
_malloc_box_cap(c3_d len_d, c3_d cap_d)
{
  if (!BoxArena->ini_t)
  {
    u3m_bail(c3__fail);
  }

  void* lag_v = BoxArena->nex_y;

  if (cap_d >= UINT64_MAX - 16)
  {
    u3m_bail(c3__fail);
  }
  c3_d pac_d = cap_d + 16; // c3_d for length + capacity

  c3_y* nex_y = BoxArena->nex_y + pac_d;
  nex_y = c3_align(nex_y, 16, C3_ALGHI);
  
  if (nex_y >= BoxArena->end_y)
  { // OOM, jump out to increase the arena size and try again
    _longjmp(*BoxArena->esc_u, c3__box);
  }

  *((c3_d*)lag_v) = len_d;
  *((c3_d*)lag_v + 1) = cap_d;

  BoxArena->nex_y = nex_y;
  return ((c3_d*)lag_v + 2);
}

static void*
_calloc_box(size_t num_i, size_t len_i)
{
  size_t byt_i = num_i * len_i;
  if (byt_i / len_i != num_i)
  {
    u3m_bail(c3__fail);
  }
  if (byt_i > UINT64_MAX - 16)
  {
    u3m_bail(c3__fail);
  }
  c3_d byt_d = byt_i;
  return _malloc_box_cap(byt_d, byt_d);
}

static void*
_realloc_box(void* lag_v, size_t old_i, size_t new_i)
{
  if (!BoxArena->ini_t)
  {
    u3m_bail(c3__fail);
  }
  if (!lag_v)
  {
    return _calloc_box(new_i, 1);
  }
  c3_d old_d = *((c3_d*)lag_v - 2);
  c3_d cap_d = *((c3_d*)lag_v - 1);
  if (new_i >= UINT64_MAX)
  {
    u3m_bail(c3__fail);
  }
  c3_d len_d = new_i;
  if (len_d <= cap_d)
  {
    *((c3_d*)lag_v - 2) = len_d;
    return lag_v;
  }

  // while (cap_d <= len_d)
  // {
  //   cap_d *= 2;
  // }
  cap_d <<= c3_bits_chub(len_d) - c3_bits_chub(cap_d);
  cap_d <<= (cap_d <= len_d);
  
  //  overflow check
  if (cap_d <= len_d)
    u3m_bail(c3__fail);

  void* new_v = _malloc_box_cap(len_d, cap_d);
  memcpy(new_v, lag_v, old_d);

  return new_v;
}

static void
_free_box(void* lag_v)
{
  if (!BoxArena->ini_t)
  {
    u3m_bail(c3__fail);
  }
  // noop
}

// bailing allocator to prevent wasm3 from touching the arenas

static void*
_calloc_bail(size_t num_i, size_t len_i)
{
  u3m_bail(c3__fail);
}

static void*
_realloc_bail(void* lag_v, size_t old_i, size_t new_i)
{
  u3m_bail(c3__fail);
}

static void
_free_bail(void* lag_v)
{
  u3m_bail(c3__fail);
}


static u3_noun
_atoms_from_stack(void** valptrs, c3_h n, c3_y* types)
{
  u3_noun out = u3_nul;
  while (n--)
  {
    switch (types[n])
    {  // TODO 64 bit vere
      case c_m3Type_i32:
      case c_m3Type_f32:
      {
        out = u3nc(u3i_half(*(c3_h*)valptrs[n]), out);
        break;
      }
      case c_m3Type_i64:
      case c_m3Type_f64:
      {
        out = u3nc(u3i_chub(*(c3_d*)valptrs[n]), out);
        break;
      }
      default:
      {
        return u3m_bail(c3__fail);
      }
    }
  }
  return out;
}

//  RETAIN argument
static c3_o
_atoms_to_stack(u3_noun atoms, void** valptrs, c3_h n, c3_y* types)
{
  for (c3_h i = 0; i < n; i++)
  {
    if (c3y == u3ud(atoms))
    {
      return c3n;
    }
    u3_noun atom;
    u3x_cell(atoms, &atom, &atoms);
    if (c3n == u3ud(atom))
    {
      return u3m_bail(c3__fail);
    }
    switch (types[i])
    {
      case c_m3Type_i32:
      case c_m3Type_f32:
      {
        *(c3_h*)valptrs[i] = u3r_half(0, atom);
        break;
      }
      case c_m3Type_i64:
      case c_m3Type_f64:
      {
        *(c3_d*)valptrs[i] = u3r_chub(0, atom);
        break;
      }
      default:
      {
        return u3m_bail(c3__fail);
      }
    }
  }
  return __(u3_nul == atoms);
}

static u3_noun
_coins_from_stack(void** valptrs, c3_h n, c3_y* types)
{
  u3_noun out = u3_nul;
  while (n--)
  {
    switch (types[n])
    {  // TODO 64 bit vere
      case c_m3Type_i32:
      {
        out = u3nc(u3nc(c3__i32, u3i_half(*(c3_h*)valptrs[n])), out);
        break;
      }
      case c_m3Type_i64:
      {
        out = u3nc(u3nc(c3__i64, u3i_chub(*(c3_d*)valptrs[n])), out);
        break;
      }
      case c_m3Type_f32:
      {
        out = u3nc(u3nc(c3__f32, u3i_half(*(c3_h*)valptrs[n])), out);
        break;
      }
      case c_m3Type_f64:
      {
        out = u3nc(u3nc(c3__f64, u3i_chub(*(c3_d*)valptrs[n])), out);
        break;
      }
      default:
      {
        return u3m_bail(c3__fail);
      }
    }
  }
  return out;
}

//  RETAIN argument
static c3_o
_coins_to_stack(u3_noun coins, void** valptrs, c3_h n, c3_y* types)
{
  for (c3_h i = 0; i < n; i++)
  {
    if (c3y == u3ud(coins))
    {
      return c3n;
    }
    u3_noun coin;
    u3x_cell(coins, &coin, &coins);
    if (c3y == u3ud(coin))
    {
      return u3m_bail(c3__fail);
    }
    u3_noun tag, value;
    u3x_cell(coin, &tag, &value);
    if (c3n == u3ud(value))
    {
      return u3m_bail(c3__fail);
    }
    switch (types[i])
    {
      case c_m3Type_i32:
      {
        if (c3__i32 != tag)
        {
          return c3n;
        }
        *(c3_h*)valptrs[i] = u3r_half(0, value);
        break;
      }
      case c_m3Type_i64:
      {
        if (c3__i64 != tag)
        {
          return c3n;
        }
        *(c3_d*)valptrs[i] = u3r_chub(0, value);
        break;
      }
      case c_m3Type_f32:
      {
        if (c3__f32 != tag)
        {
          return c3n;
        }
        *(c3_h*)valptrs[i] = u3r_half(0, value);
        break;
      }
      case c_m3Type_f64:
      {
        if (c3__f64 != tag)
        {
          return c3n;
        }
        *(c3_d*)valptrs[i] = u3r_chub(0, value);
        break;
      }
      default:
      {
        return u3m_bail(c3__fail);
      }
    }
  }
  return __(u3_nul == coins);
}

static c3_t
_deterministic_trap(M3Result result)
{
  return ( result == m3Err_trapOutOfBoundsMemoryAccess
        || result == m3Err_trapDivisionByZero
        || result == m3Err_trapIntegerOverflow
        || result == m3Err_trapIntegerConversion
        || result == m3Err_trapIndirectCallTypeMismatch
        || result == m3Err_trapTableIndexOutOfRange
        || result == m3Err_trapTableElementIsNull
        || result == UrwasmArrowExit
  );
}

static u3_noun
_reduce_monad(u3_noun monad, lia_state* sat_u)
{
  u3_noun monad_bat = u3h(monad);
  if (c3y == u3r_sing(monad_bat, sat_u->match->call_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->call_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  call
    u3_atom name = u3x_atom(u3at(arr_sam_2, monad));
    u3_noun args = u3at(arr_sam_3, monad);

    c3_w met_w = u3r_met(3, name);
    if ( UINT32_MAX <= met_w )
    {
      return u3m_bail(c3__fail);
    }
    c3_c* name_c = u3a_malloc(met_w + 1);
    u3r_bytes(0, met_w, (c3_y*)name_c, name);
    name_c[met_w] = 0;

    M3Result result;

    IM3Function f;
    result = m3_FindFunction(&f, sat_u->wasm_module->runtime, name_c);

    if (result)
    {
      fprintf(stderr, ERR("function %s search error: %s"), name_c, result);
      return u3m_bail(c3__fail);
    }

    c3_h n_in  = f->funcType->numArgs;
    c3_h n_out = f->funcType->numRets;
    c3_y* types = f->funcType->types;

    c3_d *vals_in = u3a_calloc(n_in, sizeof(c3_d));
    void **valptrs_in = u3a_calloc(n_in, sizeof(void*));
    for (c3_h i = 0; i < n_in; i++)
    {
      valptrs_in[i] = &vals_in[i];
    }

    c3_d *vals_out = u3a_calloc(n_out, sizeof(c3_d));
    void **valptrs_out = u3a_calloc(n_out, sizeof(void*));
    for (c3_h i = 0; i < n_out; i++)
    {
      valptrs_out[i] = &vals_out[i];
    }

    if (c3n == _atoms_to_stack(args, valptrs_in, n_in, (types+n_out)))
    {
      fprintf(stderr, ERR("function %s wrong number of args"), name_c);
      return u3m_bail(c3__fail);
    }

    c3_h edge_1 = sat_u->wasm_module->runtime->edge_suspend;

    // printf("\r\n\r\n invoke %s\r\n\r\n", name_c);

    { // push on suspend stacks
      c3_d f_idx_d = f - sat_u->wasm_module->functions;
      m3_SuspendStackPush64(sat_u->wasm_module->runtime, f_idx_d);
      m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_call);
      m3_SuspendStackPushExtTag(sat_u->wasm_module->runtime);
      _push_list(
        u3nc(lst_call, u3k(name)),
        &sat_u->susp_list
      );
    }

    M3Result result_call = m3_Call(f, n_in, (const void**)valptrs_in);
    // printf("\r\n done %s\r\n", name_c);

    if (result_call != m3Err_ComputationBlock
      && result_call != m3Err_SuspensionError)
    { // pop suspend stacks
      m3_SuspendStackPopExtTag(sat_u->wasm_module->runtime);
      c3_d tag;
      m3_SuspendStackPop64(sat_u->wasm_module->runtime, &tag);
      if (tag != -1 && tag != west_call)
      {
        printf(ERR("call tag mismatch: %"PRIc3_d), tag);
        return u3m_bail(c3__fail);
      }
      m3_SuspendStackPop64(sat_u->wasm_module->runtime, NULL);
      u3_noun frame = _pop_list(&sat_u->susp_list);
      if (u3_none != frame && lst_call != u3h(frame))
      {
        printf(ERR("wrong frame: call"));
        return u3m_bail(c3__fail);
      }
      u3z(frame);
    }

    u3_noun yil;
    if (result_call == m3Err_ComputationBlock)
    {
      yil = sat_u->arrow_yil;
      sat_u->arrow_yil = u3_none;
      if (yil == u3_none)
      {
        return u3m_bail(c3__fail);
      }
    }
    else if (_deterministic_trap(result_call))
    {
      fprintf(stderr, WUT("%s call trapped: %s"), name_c, result_call);
      yil = u3nc(2, 0);
    }
    else if (result_call == m3Err_functionImportMissing)
    {
      return u3m_bail(c3__exit);
    }
    else if (result_call)
    {
      fprintf(stderr, ERR("%s call failed: %s"), name_c, result_call);
      return u3m_bail(c3__fail);
    }
    else
    {
      result = m3_GetResults(f, n_out, (const void**)valptrs_out);
      if (result)
      {
        fprintf(stderr, ERR("function %s failed to get results"), name_c);
        return u3m_bail(c3__fail);
      }
      yil = u3nc(0, _atoms_from_stack(valptrs_out, n_out, types));
    }

    c3_h edge_2 = sat_u->wasm_module->runtime->edge_suspend;
    if (edge_1 != edge_2 && !result_call)
    {
      fprintf(stderr, ERR("imbalanced suspension stack on succesfull return: %u vs %u"), edge_1, edge_2);
      return u3m_bail(c3__fail);
    }

    u3a_free(name_c);
    u3a_free(vals_in);
    u3a_free(valptrs_in);
    u3a_free(vals_out);
    u3a_free(valptrs_out);
    u3z(monad);

    return yil;
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->memread_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->memread_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  memread
    u3_atom ptr = u3x_atom(u3at(arr_sam_2, monad));
    u3_noun len = u3at(arr_sam_3, monad);

    c3_h ptr_h = u3r_half(0, ptr);
    c3_h len_h = ( (1U << 31) > len ) ? len : u3m_bail(c3__fail);
    c3_h len_buf_h;
    c3_y* buf_y = m3_GetMemory(sat_u->wasm_module->runtime, &len_buf_h, 0);

    if (buf_y == NULL)
    {
      fprintf(stderr, ERR("memread failed to get memory"));
      return u3m_bail(c3__fail);
    }

    if (ptr_h + len_h > len_buf_h)
    {
      fprintf(stderr, ERR("memread out of bounds"));
      return u3m_bail(c3__fail);
    }

    u3z(monad);
    return u3nt(0, len_h, u3i_bytes(len_h, (buf_y + ptr_h)));
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->memwrite_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->memwrite_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  memwrite
    u3_atom ptr = u3x_atom(u3at(arr_sam_2, monad));
    u3_noun len = u3at(arr_sam_6, monad);
    u3_noun src = u3at(arr_sam_7, monad);

    c3_h ptr_h = u3r_half(0, ptr);
    c3_h len_h = ( (1U << 31) > len ) ? len : u3m_bail(c3__fail);

    c3_h len_buf_h;
    c3_y* buf_y = m3_GetMemory(sat_u->wasm_module->runtime, &len_buf_h, 0);

    if (buf_y == NULL)
    {
      fprintf(stderr, ERR("memwrite failed to get memory"));
      return u3m_bail(c3__fail);
    }

    if (ptr_h + len_h > len_buf_h)
    {
      fprintf(stderr, ERR("memwrite out of bounds"));
      return u3m_bail(c3__fail);
    }

    u3r_bytes(0, len_h, (buf_y + ptr_h), u3x_atom(src));
    
    u3z(monad);
    return u3nc(0, 0);
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->call_ext_bat))
  {
    //  call-ext
    if (u3_nul == sat_u->lia_shop)
    {
      // Suspended computation will have exactly one blocking point, which
      // must be at the top of the stack. You are at this point.
      // There is no useful info to be saved here, name/args are not enough
      // to qualify the external call, which can and will be nondeterministic
      // (like all IO in urbit)
      //
      // On wasm3 side op_CallRaw will store the information about the
      // called function. It shall be the top frame of the suspension stack,
      // since only Lia can block, so wasm3 has to call Lia to get blocked.
      //
      // A frame is pushed in wasm3 to trigger the callback and signal to
      // _apply_diff that the computation is blocked
      //
      m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_call_ext);
      m3_SuspendStackPushExtTag(sat_u->wasm_module->runtime);

      u3_noun name = u3at(arr_sam_2, monad);
      u3_noun args = u3at(arr_sam_3, monad);

      u3_noun yil = u3nt(1, u3k(name), u3k(args));
      u3z(monad);
      return yil;
    }
    else
    {
      u3z(monad);

      u3_noun lia_buy, tel;
      u3x_cell(sat_u->lia_shop, &lia_buy, &tel);
      u3_noun yil = u3nc(0, u3k(lia_buy));
      u3k(tel);
      u3z(sat_u->lia_shop);
      sat_u->lia_shop = tel;
      return yil;
    }
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->try_bat))
  {
    //  try
    u3_noun monad_b = u3at(60, monad);
    u3_noun cont = u3at(61, monad);
    u3_weak yil;
    { // push on suspend stacks
      m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_try);
      m3_SuspendStackPushExtTag(sat_u->wasm_module->runtime);
      _push_list(u3nc(lst_try, u3k(cont)), &sat_u->susp_list);
    }
    {
      yil = _reduce_monad(u3k(monad_b), sat_u);

      if (1 != u3h(yil))
      { // pop suspend stacks
        m3_SuspendStackPopExtTag(sat_u->wasm_module->runtime);
        c3_d tag;
        m3_SuspendStackPop64(sat_u->wasm_module->runtime, &tag);
        if (tag != -1 && tag != west_try)
        {
          printf(ERR("try tag mismatch: %"PRIc3_d), tag);
          return u3m_bail(c3__fail);
        }
        u3_noun frame = _pop_list(&sat_u->susp_list);
        if (u3_none != frame && lst_try != u3h(frame))
        {
          printf(ERR("wrong frame: try"));
          return u3m_bail(c3__fail);
        }
        u3z(frame);
      }

      if (0 == u3h(yil))
      {
        u3_noun monad_cont = uw_slam_check(
          u3k(cont),
          u3k(u3t(yil)),
          sat_u->is_stateful
        );
        u3z(yil);
        u3z(monad);
        return _reduce_monad(monad_cont, sat_u);
      }
    }

    u3z(monad);
    return yil;
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->catch_bat))
  {
    //  catch
    u3_noun monad_try = u3at(120, monad);
    u3_noun monad_catch = u3at(121, monad);
    u3_noun cont = u3at(61, monad);
    u3_weak yil;

    {
      { // push on suspend stacks
        m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_catch_try);
        m3_SuspendStackPushExtTag(sat_u->wasm_module->runtime);
        _push_list(
          u3nt(lst_catch_try, u3k(monad_catch), u3k(cont)),
          &sat_u->susp_list
        );
      }
      yil = _reduce_monad(u3k(monad_try), sat_u);

      if (1 != u3h(yil))
      { // pop suspend stacks
        m3_SuspendStackPopExtTag(sat_u->wasm_module->runtime);
        c3_d tag;
        m3_SuspendStackPop64(sat_u->wasm_module->runtime, &tag);
        if (tag != -1 && tag != west_catch_try)
        {
          printf(ERR("catch-try tag mismatch: %"PRIc3_d), tag);
          return u3m_bail(c3__fail);
        }
        u3_noun frame = _pop_list(&sat_u->susp_list);
        if (u3_none != frame && lst_catch_try != u3h(frame))
        {
          printf(ERR("wrong frame: catch-try"));
          return u3m_bail(c3__fail);
        }
        u3z(frame);
      }

      if (0 == u3h(yil))
      {
        u3_noun monad_cont = uw_slam_check(
          u3k(cont),
          u3k(u3t(yil)),
          sat_u->is_stateful
        );
        u3z(yil);
        u3z(monad);
        return _reduce_monad(monad_cont, sat_u);
      }
      else if (2 == u3h(yil))
      {
        u3z(yil);

        { // push on suspend stacks
          m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_catch_err);
          m3_SuspendStackPushExtTag(sat_u->wasm_module->runtime);
          _push_list(
            u3nc(lst_catch_err, u3k(cont)),
            &sat_u->susp_list
          );
        }

        yil = _reduce_monad(u3k(monad_catch), sat_u);

        if (1 != u3h(yil))
        { // pop suspend stacks
          m3_SuspendStackPopExtTag(sat_u->wasm_module->runtime);
          c3_d tag;
          m3_SuspendStackPop64(sat_u->wasm_module->runtime, &tag);
          if (tag != -1 && tag != west_catch_err)
          {
            printf(ERR("catch-err tag mismatch: %"PRIc3_d), tag);
            return u3m_bail(c3__fail);
          }
          u3_noun frame = _pop_list(&sat_u->susp_list);
          if (u3_none != frame && lst_catch_err != u3h(frame))
          {
            printf(ERR("wrong frame: catch-err"));
            return u3m_bail(c3__fail);
          }
          u3z(frame);
        }

        if (0 == u3h(yil))
        {
          u3_noun monad_cont = uw_slam_check(
            u3k(cont),
            u3k(u3t(yil)),
            sat_u->is_stateful
          );
          u3z(yil);
          u3z(monad);
          return _reduce_monad(monad_cont, sat_u);
        }
      }
    }

    u3z(monad);
    return yil;
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->return_bat))
  {
    //  return
    u3_noun yil = u3nc(0, u3k(u3at(30, monad)));
    u3z(monad);
    return yil;
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->global_set_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->global_set_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  global-set
    u3_atom name = u3x_atom(u3at(arr_sam_2, monad));
    u3_atom value = u3x_atom(u3at(arr_sam_3, monad));

    c3_w met_w = u3r_met(3, name);
    if ( UINT32_MAX <= met_w )
    {
      return u3m_bail(c3__fail);
    }
    c3_c* name_c = u3a_malloc(met_w + 1);
    u3r_bytes(0, met_w, (c3_y*)name_c, name);
    name_c[met_w] = 0;
    
    IM3Global glob = m3_FindGlobal(sat_u->wasm_module, name_c);

    if (!glob)
    {
      fprintf(stderr, ERR("global %s not found"), name_c);
      return u3m_bail(c3__fail);
    }

    if (!glob->isMutable)
    {
      fprintf(stderr, ERR("global %s not mutable"), name_c);
      return u3m_bail(c3__fail);
    }

    M3TaggedValue glob_value;
    M3Result result = m3_GetGlobal(glob, &glob_value);
    if (result)
    {
      fprintf(stderr, ERR("couldn't get global %s: %s"), name_c, result);
      return u3m_bail(c3__fail);
    }
    switch (glob_value.type)
    {
      default:
      {
        return u3m_bail(c3__fail);
      }
      case c_m3Type_i32:
      {
        glob_value.value.i32 = u3r_half(0, value);
        break;
      }
      case c_m3Type_i64:
      {
        glob_value.value.i64 = u3r_chub(0, value);
        break;
      }
      case c_m3Type_f32:
      {
        glob_value.value.f32 = u3r_half(0, value);
        break;
      }
      case c_m3Type_f64:
      {
        glob_value.value.f64 = u3r_chub(0, value);
        break;
      }
    }
    result = m3_SetGlobal(glob, &glob_value);
    if (result)
    {
      fprintf(stderr, ERR("couldn't set global %s: %s"), name_c, result);
      return u3m_bail(c3__fail);
    }
    u3z(monad);
    u3a_free(name_c);
    return u3nc(0, 0);
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->global_get_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->global_get_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  global-get
    u3_atom name = u3x_atom(u3at(arr_sam, monad));

    c3_w met_w = u3r_met(3, name);
    if ( UINT32_MAX <= met_w )
    {
      return u3m_bail(c3__fail);
    }
    c3_c* name_c = u3a_malloc(met_w + 1);
    u3r_bytes(0, met_w, (c3_y*)name_c, name);
    name_c[met_w] = 0;

    IM3Global glob = m3_FindGlobal(sat_u->wasm_module, name_c);
    if (!glob)
    {
      fprintf(stderr, ERR("global %s not found"), name_c);
      return u3m_bail(c3__fail);
    }

    M3TaggedValue glob_value;
    M3Result result = m3_GetGlobal(glob, &glob_value);
    if (result)
    {
      fprintf(stderr, ERR("couldn't get global %s: %s"), name_c, result);
      return u3m_bail(c3__fail);
    }

    u3_noun out;
    switch (glob_value.type)
    {
      default:
      {
        return u3m_bail(c3__fail);
      }
      case c_m3Type_i32:
      {
        out = u3i_half(glob_value.value.i32);
        break;
      }
      case c_m3Type_i64:
      {
        out = u3i_chub(glob_value.value.i64);
        break;
      }
      case c_m3Type_f32:
      {
        out = u3i_half(glob_value.value.f32);
        break;
      }
      case c_m3Type_f64:
      {
        out = u3i_chub(glob_value.value.f64);
        break;
      }
    }

    u3z(monad);
    u3a_free(name_c);
    return u3nc(0, out);

  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->mem_size_bat))
  {
    if (c3n == u3r_sing(u3at(MONAD_CTX, monad), sat_u->match->mem_size_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  memory-size
    if (!sat_u->wasm_module->memoryInfo.hasMemory)
    {
      fprintf(stderr, ERR("memsize no memory"));
      return u3m_bail(c3__fail);
    }
    c3_h num_pages = sat_u->wasm_module->runtime->memory.numPages;

    u3z(monad);
    return u3nc(0, u3i_half(num_pages));
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->mem_grow_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->mem_grow_ctx))
    {
      return u3m_bail(c3__fail);
    }
    //  memory-grow
    if (!sat_u->wasm_module->memoryInfo.hasMemory)
    {
      fprintf(stderr, ERR("memgrow no memory"));
      return u3m_bail(c3__fail);
    }

    u3_noun delta = u3at(arr_sam, monad);

    c3_s delta_s = ( (1U << 16) > delta ) ? delta : u3m_bail(c3__fail);

    c3_h n_pages = sat_u->wasm_module->runtime->memory.numPages;
    c3_h required_pages = n_pages + delta_s;

    M3Result result = ResizeMemory(sat_u->wasm_module->runtime, required_pages);

    if (result)
    {
      fprintf(stderr, ERR("failed to resize memory: %s"), result);
      return u3m_bail(c3__fail);
    }

    u3z(monad);
    return u3nc(0, u3i_half(n_pages));
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->get_acc_bat))
  {
    u3z(monad);
    return u3nc(0, u3k(sat_u->acc));
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->set_acc_bat))
  {
    u3_noun new = u3k(u3at(arr_sam, monad));
    u3z(monad);
    u3z(sat_u->acc);
    sat_u->acc = new;
    return u3nc(0, 0);
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->get_all_glob_bat))
  {
    if (c3n == u3r_sing(u3at(MONAD_CTX, monad), sat_u->match->get_all_glob_ctx))
    {
      return u3m_bail(c3__fail);
    }
    u3z(monad);
    u3_noun atoms = u3_nul;
    c3_h n_globals = sat_u->wasm_module->numGlobals;
    c3_h n_globals_import = sat_u->wasm_module->numGlobImports;
    while (n_globals-- > n_globals_import)
    {
      M3Global glob = sat_u->wasm_module->globals[n_globals];
      switch (glob.type)
      {
        default:
        {
          return u3m_bail(c3__fail);
        }
        case c_m3Type_i32:
        {
          atoms = u3nc(u3i_half(glob.intValue), atoms);
          break;
        }
        case c_m3Type_i64:
        {
          atoms = u3nc(u3i_chub(glob.intValue), atoms);
          break;
        }
        case c_m3Type_f32:
        {
          atoms = u3nc(u3i_half(glob.f32Value), atoms);
          break;
        }
        case c_m3Type_f64:
        {
          atoms = u3nc(u3i_chub(glob.f64Value), atoms);
          break;
        }
      }
    }
    return u3nc(0, atoms);
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->set_all_glob_bat))
  {
    if (c3n == u3r_sing(u3at(ARROW_CTX, monad), sat_u->match->set_all_glob_ctx))
    {
      return u3m_bail(c3__fail);
    }
    u3_noun atoms = u3at(arr_sam, monad);
    c3_h n_globals = sat_u->wasm_module->numGlobals;
    c3_h n_globals_import = sat_u->wasm_module->numGlobImports;
    for (c3_h i = n_globals_import; i < n_globals; i++)
    {
      IM3Global glob = &sat_u->wasm_module->globals[i];
      u3_noun atom;
      u3x_cell(atoms, &atom, &atoms);
      u3x_atom(atom);
      switch (glob->type)
      {
        default:
        {
          return u3m_bail(c3__fail);
        }
        case c_m3Type_i32:
        {
          glob->intValue = u3r_half(0, atom);
          break;
        }
        case c_m3Type_i64:
        {
          glob->intValue = u3r_chub(0, atom);
          break;
        }
        case c_m3Type_f32:
        {
          glob->f32Value = u3r_half(0, atom);
          break;
        }
        case c_m3Type_f64:
        {
          glob->f64Value = u3r_chub(0, atom);
          break;
        }
      }
    }
    if (u3_nul != atoms)
    {
      fprintf(stderr, WUT("glob list too long"));
      return u3m_bail(c3__exit);
    }
    u3z(monad);
    return u3nc(0, 0);
  }
  else if (c3y == u3r_sing(monad_bat, sat_u->match->fail_bat))
  {
    u3z(monad);
    return u3nc(2, 0);
  }
  else
  {
    return u3m_bail(c3__fail);
  }
}

static const M3Result
_resume_callback(M3Result result_m3, IM3Runtime runtime)
{
  if (result_m3 == m3Err_ComputationBlock
    || result_m3 == m3Err_SuspensionError)
  {
    return result_m3;
  }
  M3Result result = m3Err_none;
  lia_state* sat_u = runtime->userdata_resume;
  m3_SuspendStackPopExtTag(runtime);
  c3_d tag_d;
  m3_SuspendStackPop64(runtime, &tag_d);
  switch (tag_d)
  {
    default:
    {
      u3m_bail(c3__fail);
    }
    case west_call:
    {
      c3_d f_idx_d;
      m3_SuspendStackPop64(sat_u->wasm_module->runtime, &f_idx_d);
      u3_weak frame = _pop_list(&sat_u->susp_list);
      if ( u3_none == frame ) u3m_bail(c3__fail);
      if (lst_call != u3h(frame))
      {
        printf(ERR("wrong frame: call"));
        u3m_bail(c3__fail);
      }
      u3_noun name = u3t(frame);
      c3_w met_w = u3r_met(3, name);
      if ( UINT32_MAX <= met_w )
      {
        u3m_bail(c3__fail);
      }
      c3_c* name_c = u3a_malloc(met_w + 1);
      u3r_bytes(0, met_w, (c3_y*)name_c, name);
      u3z(frame);
      name_c[met_w] = 0;

      u3_noun yil;
      if (_deterministic_trap(result_m3))
      {
        fprintf(stderr, WUT("%s call trapped: %s"), name_c, result_m3);
        yil = u3nc(2, 0);
      }
      else if (result_m3)
      {
        fprintf(stderr, ERR("%s call failed: %s"), name_c, result_m3);
        u3m_bail(c3__fail);
      }
      else
      {
        IM3Function f = runtime->modules->functions + f_idx_d;
        c3_h n_out_h = f->funcType->numRets;
        c3_d *vals_out = u3a_calloc(n_out_h, sizeof(c3_d));
        void **valptrs_out = u3a_calloc(n_out_h, sizeof(void*));
        for (c3_h i = 0; i < n_out_h; i++)
        {
          valptrs_out[i] = &vals_out[i];
        }
        M3Result result_tmp = m3_GetResults(f,
          n_out_h,
          (const void**)valptrs_out
        );
        if (result_tmp)
        {
          fprintf(stderr,
            ERR("function %s failed to get results: %s"), name_c, result_tmp
          );
          u3m_bail(c3__fail);
        }
        yil = u3nc(0,
          _atoms_from_stack(valptrs_out, n_out_h, f->funcType->types)
        );
        u3a_free(valptrs_out);
        u3a_free(vals_out);
      }
      if (u3_none != sat_u->resolution)
      {
        u3m_bail(c3__fail);
      }
      sat_u->resolution = yil;
      u3a_free(name_c);
      break;
    }

    case west_call_ext:
    {
      if (1 == u3h(sat_u->resolution))
      {
        // it's a new block, it's not yet resolved
        // restore the frame
        //
        m3_SuspendStackPush64(runtime, tag_d);
        m3_SuspendStackPushExtTag(runtime);
        result = m3Err_ComputationBlock;
      }
      // else the block is resolved and sat_u->resolution holds the result
      //
      break;
    }

    case west_try:
    {
      if (1 != u3h(sat_u->resolution))
      {
        u3_weak frame = _pop_list(&sat_u->susp_list);
        if ( u3_none == frame ) u3m_bail(c3__fail);
        if (lst_try != u3h(frame))
        {
          printf(ERR("wrong frame: try"));
          u3m_bail(c3__fail);
        }
        if (0 == u3h(sat_u->resolution))
        {
          u3_noun cont = u3t(frame);
          u3_noun p_res = u3t(sat_u->resolution);
          u3_noun monad_cont = uw_slam_check(
            u3k(cont),
            u3k(p_res),
            sat_u->is_stateful
          );
          u3z(sat_u->resolution);
          sat_u->resolution = _reduce_monad(monad_cont, sat_u);
        }
        // if %2 then nothing to do, sat_u->resolution already holds %2 result
        //
        u3z(frame);
      }
      else
      {
        // we shouldn't be here
        //
        u3m_bail(c3__fail);
      }
      break;
    }

    case west_catch_try:
    {
      if (1 != u3h(sat_u->resolution))
      {
        u3_weak frame = _pop_list(&sat_u->susp_list);
        if ( u3_none == frame ) u3m_bail(c3__fail);
        if (lst_catch_try != u3h(frame))
        {
          printf(ERR("wrong frame: catch-try"));
          u3m_bail(c3__fail);
        }
        if (0 == u3h(sat_u->resolution))
        {
          u3_noun cont = u3t(u3t(frame));
          u3_noun p_res = u3t(sat_u->resolution);
          u3_noun monad_cont = uw_slam_check(
            u3k(cont),
            u3k(p_res),
            sat_u->is_stateful
          );
          u3z(sat_u->resolution);
          sat_u->resolution = _reduce_monad(monad_cont, sat_u);
        }
        // %2
        //
        else
        {
          u3_noun cont = u3t(u3t(frame));
          u3_noun monad_catch = u3h(u3t(frame));
          { // push on suspend stacks
            m3_SuspendStackPush64(sat_u->wasm_module->runtime, west_catch_err);
            m3_SuspendStackPushExtTag(runtime);
            _push_list(
              u3nc(lst_catch_err, u3k(cont)),
              &sat_u->susp_list
            );
          }

          u3_noun yil = _reduce_monad(u3k(monad_catch), sat_u);

          if (1 != u3h(yil))
          { // pop suspend stacks
            m3_SuspendStackPopExtTag(runtime);
            c3_d tag;
            m3_SuspendStackPop64(sat_u->wasm_module->runtime, &tag);
            if (tag != -1 && tag != west_catch_err)
            {
              printf(ERR("catch-err tag mismatch: %"PRIc3_d), tag);
              u3m_bail(c3__fail);
            }
            u3_weak frame1 = _pop_list(&sat_u->susp_list);
            if ( u3_none == frame1 ) u3m_bail(c3__fail);
            if (lst_catch_err != u3h(frame1))
            {
              printf(ERR("wrong frame: catch-err"));
              u3m_bail(c3__fail);
            }
            u3z(frame1);
          }

          if (2 == u3h(yil))
          {
            // sat_u->resolution already has %2, do nothing
            u3z(yil);
          }
          else if (1 == u3h(yil))
          {
            u3z(sat_u->resolution);
            sat_u->resolution = yil;
          }
          else  // %0
          {
            u3_noun p_res = u3t(yil);
            u3_noun monad_cont = uw_slam_check(
              u3k(cont),
              u3k(p_res),
              sat_u->is_stateful
            );
            u3z(sat_u->resolution);
            u3z(yil);
            sat_u->resolution = _reduce_monad(monad_cont, sat_u);
          }
        }
        u3z(frame);
      }
      else
      {
        // we shouldn't be here
        //
        u3m_bail(c3__fail);
      }
      break;
    }
    case west_catch_err:
    {
      if (1 != u3h(sat_u->resolution))
      {
        u3_weak frame = _pop_list(&sat_u->susp_list);
        if ( u3_none == frame ) u3m_bail(c3__fail);
        if (lst_catch_err != u3h(frame))
        {
          printf(ERR("wrong frame: catch-err"));
          u3m_bail(c3__fail);
        }
        if (0 == u3h(sat_u->resolution))
        {
          u3_noun cont = u3t(frame);
          u3_noun p_res = u3t(sat_u->resolution);
          u3_noun monad_cont = uw_slam_check(
            u3k(cont),
            u3k(p_res),
            sat_u->is_stateful
          );
          u3z(sat_u->resolution);
          sat_u->resolution = _reduce_monad(monad_cont, sat_u);
        }
        // if %2 then nothing to do, sat_u->resolution already holds %2 result
        //
        u3z(frame);
      }
      else
      {
        // we shouldn't be here
        //
        u3m_bail(c3__fail);
      }
      break;
    }
    case west_link_wasm:
    {
      if (1 != u3h(sat_u->resolution))
      {
        c3_d _sp_offset_d, func_idx_d;
        m3_SuspendStackPop64(runtime, &func_idx_d);
        m3_SuspendStackPop64(runtime, &_sp_offset_d);
        if (2 == u3h(sat_u->resolution))
        {
          u3z(sat_u->resolution);
          sat_u->resolution = u3_none;
          result = UrwasmArrowExit;
        }
        else  // %0
        {
          IM3Function f = runtime->modules->functions + func_idx_d;
          uint64_t * _sp = (uint64_t *)(runtime->base + _sp_offset_d);
          c3_h n_out = f->funcType->numRets;
          c3_y* types = f->funcType->types;
          void **valptrs_out = u3a_calloc(n_out, sizeof(void*));
          const char *mod = f->import.moduleUtf8;
          const char *name = f->import.fieldUtf8;
          for (c3_h i = 0; i < n_out; i++)
          {
            valptrs_out[i] = &_sp[i];
          }
          c3_o pushed = _coins_to_stack(
            u3t(sat_u->resolution),
            valptrs_out,
            n_out,
            types
          );

          if (c3n == pushed)
          {
            printf(ERR("import result type mismatch: %s/%s"), mod, name);
            result = "import result type mismatch";
          }

          u3z(sat_u->resolution);
          sat_u->resolution = u3_none;
          u3a_free(valptrs_out);
        }
      }
      else
      {
        // we shouldn't be here
        //
        u3m_bail(c3__fail);
      }
      break;
    }
  }
  
  return result;
}

//  TRANSFERS sat_u->arrow_yil if m3Err_ComputationBlock is thrown
static const void *
_link_wasm_with_arrow_map(
  IM3Runtime runtime,
  IM3ImportContext _ctx,
  uint64_t * _sp,
  void * _mem
)
{
  const char *mod = _ctx->function->import.moduleUtf8;
  const char *name = _ctx->function->import.fieldUtf8;
  lia_state* sat_u = _ctx->userdata;

  u3_noun key = u3nc(u3i_string(mod), u3i_string(name));
  u3_weak arrow = u3kdb_get(u3k(sat_u->map), key);
  if (u3_none == arrow)
  {
    fprintf(stderr, ERR("import not found: %s/%s"), mod, name);
    return m3Err_functionImportMissing;
  }
  c3_h n_in  = _ctx->function->funcType->numArgs;
  c3_h n_out = _ctx->function->funcType->numRets;
  c3_y* types = _ctx->function->funcType->types;
  void **valptrs_in = u3a_calloc(n_in, sizeof(void*));
  for (c3_h i = 0; i < n_in; i++)
  {
    valptrs_in[i] = &_sp[i+n_out];
  }
  void **valptrs_out = u3a_calloc(n_out, sizeof(void*));
  for (c3_h i = 0; i < n_out; i++)
  {
    valptrs_out[i] = &_sp[i];
  }
  
  u3_noun coin_wasm_list = _coins_from_stack(valptrs_in, n_in, (types+n_out));
  
  { // push on suspend stacks
    m3_SuspendStackPush64(runtime, (c3_d)((c3_y*)_sp - (c3_y*)runtime->base));
    c3_d func_idx_d = _ctx->function - runtime->modules->functions;
    m3_SuspendStackPush64(runtime, func_idx_d);
    m3_SuspendStackPush64(runtime, west_link_wasm);
    m3_SuspendStackPushExtTag(runtime);
  }

  u3_noun script = uw_slam_check(arrow, coin_wasm_list, sat_u->is_stateful);
  u3_noun yil = _reduce_monad(script, sat_u); 

  M3Result result = m3Err_none;

  if (1 != u3h(yil))
  { // pop suspend stacks
    m3_SuspendStackPopExtTag(runtime);
    c3_d tag;
    m3_SuspendStackPop64(runtime, &tag);
    if (tag != -1 && tag != west_link_wasm)
    {
      printf(ERR("west_link tag mismatch: %"PRIc3_d), tag);
      u3m_bail(c3__fail);
    }
    m3_SuspendStackPop64(runtime, NULL);
    m3_SuspendStackPop64(runtime, NULL);

  }

  if (1 == u3h(yil))
  {
    if (sat_u->arrow_yil != u3_none)
    {
      u3z(yil);
      result = "non-empty sat_u->arrow_yil on block";
    }
    else
    {
      sat_u->arrow_yil = yil;
      result = m3Err_ComputationBlock;  // start suspending if not yet suspending
    }
  }
  else if (2 == u3h(yil))
  {
    u3z(yil);
    result = UrwasmArrowExit;
  }
  else
  {
    c3_o pushed = _coins_to_stack(u3t(yil), valptrs_out, n_out, types);
    u3z(yil);
    if (c3n == pushed)
    {
      fprintf(stderr, ERR("import result type mismatch: %s/%s"), mod, name);
      result = "import result type mismatch";
    }
  }
  u3a_free(valptrs_in);
  u3a_free(valptrs_out);
  return result;
}

//  key: [uw_run_m seed]
//  stored nouns:
//    $@  ~                                       ::  tombstone value
//    $:  yield=*                                 ::  +2
//        queue=(list script)                     ::  +6
//        box_arena=[buffer=octs padding=@]       ::  [[+56 +57] +29]
//        memory=[buffer=octs max_stack_offset=@] ::  [[+120 +121] +61]
//        runtime_offset=@                        ::  +62
//        lia_shop=(list)                         ::  +126
//        acc=*                                   ::  +254
//        susp_list=(list)                        ::  +255
//    ==
// seed RETAINED, produces the saved state (or u3_none, or ~ for a tombstone)
static u3_weak
_find_tag(c3_m tag_m, u3_noun seed)
{
  //  XX order of search matters (sentinel value ~
  //  from previous invocation is closer to the home road)
  //  and u3z_find_m searches from home road down, which is the opposite
  //  of what we want
  //
  u3_noun key = u3z_key(tag_m, seed);
  u3_weak get = u3z_find_up(key);
  u3z(key);
  return get;
}

static u3_weak
_find_state(u3_noun seed, c3_t* ork_t)
{
  u3_weak get = _find_tag(uw_ord_m, seed);
  if ( (u3_none != get) && (u3_nul != get) )
  {
    *ork_t = 1;
    return get;
  }
  *ork_t = 0;
  return _find_tag(uw_run_m, seed);
}

// hint, seed RETAINED; get (a result of _find_state) TRANSFERRED
// on success allocates sat_u->wasm_module->runtime->memory.mallocated
// and initializes the arenas. siz_h is the size to give a lazy code arena,
// or 0 for the default.
// hot_u, if not NULL, is the live instance sat_u belongs to: with liv_t it
// already holds this very state and only the nouns are read; without, the
// state is built in it (heap buffers) in place of loom arenas.
//
// produces 0 if there is no usable saved state, 1 if it is loaded, and 2 if
// it could not be built in hot_u for want of memory (nothing of ours is
// left behind; the caller loads it the ordinary way)
static c3_y
_get_state(u3_noun hint,
           u3_noun seed,
           lia_state* sat_u,
           c3_h siz_h,
           u3_weak get,
           uw_hot* hot_u,
           c3_t liv_t)
{
  //  inside +mice the cache is handed to hoon as one map keyed by seed, so
  //  states are kept there in the one form every runtime shares: no lazy
  //  compilation, unless the state already depends on it
  //
  c3_t eag_t = sat_u->cas_t;

  if (u3_none == get || u3_nul == get)
  {
    return 0;
  }
  else
  {
    u3_noun yil_previous;
    u3_noun queue;
    u3_noun p_box_buffer, q_box_buffer, pad_box;
    u3_noun p_mem_buffer, q_mem_buffer, stack_offset;
    u3_noun runtime_offset;
    u3_noun lia_shop;
    u3_noun acc;
    u3_noun susp_list;

    if ( c3n == u3r_mean(get,
        {2,   &yil_previous},
        {6,   &queue},
        {56,  &p_box_buffer},
        {57,  &q_box_buffer},
        {29,  &pad_box},
        {120, &p_mem_buffer},
        {121, &q_mem_buffer},
        {61,  &stack_offset},
        {62,  &runtime_offset},
        {126, &lia_shop},
        {254, &acc},
        {255, &susp_list})
    )
    {
      return u3m_bail(c3__fail);
    }
    c3_h box_len_h = (u3a_direct_max_h > p_box_buffer)
      ? p_box_buffer
      : u3m_bail(c3__fail);
    
    c3_h pad_h = (u3a_direct_max_h > pad_box)
      ? pad_box
      : u3m_bail(c3__fail);
    
    //  a computation that was suspended with lazily compiled code is saved
    //  (under uw_ord_m) as [runtime-offset count order used]: the functions
    //  that were compiled, in order, and the size of the code they made.
    //
    c3_t    ord_t = (c3y == u3du(runtime_offset));
    u3_noun ord_num = 0, ord_dat = 0, ord_use = 0;
    if ( ord_t )
    {
      u3_noun ord = u3t(runtime_offset);
      runtime_offset = u3h(runtime_offset);
      if (  (c3n == u3r_trel(ord, &ord_num, &ord_dat, &ord_use))
         || (c3n == u3a_is_cat(ord_num))
         || (c3n == u3ud(ord_dat))
         || (c3n == u3a_is_cat(ord_use)) )
      {
        return u3m_bail(c3__fail);
      }
    }

    c3_h run_off_h = ( (c3y == u3ud(runtime_offset))
                     && (u3a_direct_max_h > runtime_offset) )
      ? runtime_offset
      : u3m_bail(c3__fail);
    
    c3_h len_buf_h = (u3a_direct_max_h > p_mem_buffer)
      ? p_mem_buffer
      : u3m_bail(c3__fail);

    c3_h stk_off_h = (u3a_direct_max_h > stack_offset)
      ? stack_offset
      : u3m_bail(c3__fail);
    
#if UW_HOT
    if ( liv_t )
    {
      //  the instance is alive and is this state: only the nouns are needed
      //
      IM3Runtime       run_u = sat_u->wasm_module->runtime;
      M3MemoryHeader*  mem_u = run_u->memory.mallocated;
      if (  (box_len_h != hot_u->box_h)
         || (run_off_h != (c3_h)((c3_y*)run_u - hot_u->box_y))
         || (len_buf_h != mem_u->length) )
      {
        return u3m_bail(c3__fail);
      }
      sat_u->yil_previous = u3k(yil_previous);
      sat_u->queue = u3k(queue);
      sat_u->lia_shop = u3k(lia_shop);
      sat_u->acc = u3k(acc);
      sat_u->arrow_yil = u3_none;
      sat_u->susp_list = u3k(susp_list);
      u3z(get);
      return 1;
    }
    if ( hot_u )
    {
      if ( box_len_h != hot_u->box_h )
      {
        return u3m_bail(c3__fail);
      }
      _uw_arena_init_heap(BoxArena, hot_u->box_y, box_len_h);
    }
    else
#endif
    {
      _uw_arena_init_size(BoxArena, box_len_h);
    }
    u3r_bytes(pad_h, box_len_h, BoxArena->buf_y, q_box_buffer);
    M3Result result;
    IM3Runtime wasm3_runtime = (IM3Runtime)(BoxArena->buf_y + run_off_h);

    //  a suspended computation holds positions in compiled code, so that
    //  code has to be rebuilt exactly as it was: either everything in index
    //  order (it was suspended after compiling everything up front), or the
    //  recorded functions in the recorded order.
    //
    c3_t sus_t = (0 != wasm3_runtime->edge_suspend);
    c3_t laz_t = (!sus_t && !eag_t) || ord_t;
    if ( !sus_t && ord_t )
    {
      return u3m_bail(c3__fail);
    }
    sat_u->laz_t = laz_t;
    sat_u->rec_t = 0;
    sat_u->ord_h = NULL;
    sat_u->orn_h = sat_u->orc_h = 0;
#if UW_HOT
    if ( hot_u )
    {
      //  one fixed place for all the code this instance will ever compile
      //
      _uw_arena_init_heap(CodeArena, hot_u->cod_y, UW_HOT_CODE);
    }
    else
#endif
    if (laz_t)
    {
      //  the code to rebuild must fit without spilling: it is contiguous
      //
      //  (what runs after that may spill)
      //
      c3_h min_h = ord_t ? _uw_code_size((c3_d)ord_use + (1 << 16))
                         : UW_CODE_MIN;
      _uw_arena_init_size(CodeArena, c3_max(min_h, siz_h));
    }
    else
    {
      _uw_arena_init(CodeArena);
    }
    wasm3_runtime->base = BoxArena->buf_y;
    wasm3_runtime->base_transient = CodeArena->buf_y;
    m3_RewritePointersRuntime(wasm3_runtime, BoxArena->buf_y, 0 /*is_store*/);
    IM3Module wasm3_module = wasm3_runtime->modules;
    c3_h n_imports = wasm3_module->numFuncImports;
#if UW_HOT
    if ( hot_u )
    {
      //  all the instance will need from the system, before anything runs,
      //  so that a failure sends the call the ordinary way: the scratch
      //  table, the wasm memory, and the order of compilation, with room
      //  for every function (each is compiled at most once in an instance)
      //
      //  this is also where it is first known what the instance takes
      //  (the code a suspended computation needs rebuilt included), so
      //  here, before any of it is taken, is where the others make way
      //
      c3_d fun_d = (c3_d)(wasm3_module->numFunctions + 1) * 2 * sizeof(void*);
      c3_h orc_h = laz_t ? c3_max(wasm3_module->numFunctions, 1) : 0;
      c3_d mem_d = (c3_d)len_buf_h + sizeof(M3MemoryHeader);
      c3_d ned_d = (c3_d)box_len_h + fun_d + (c3_d)orc_h * sizeof(c3_h)
                 + UW_HOT_RUP(mem_d)
                 + UW_HOT_RUP(ord_t ? (c3_d)ord_use : 1);
      _uw_hot_hold();
      hot_u->fun_v = malloc((size_t)fun_d);
      hot_u->fun_d = hot_u->fun_v ? fun_d : 0;
      if ( orc_h )
      {
        sat_u->ord_h = malloc((size_t)orc_h * sizeof(c3_h));
        sat_u->orc_h = sat_u->ord_h ? orc_h : 0;
      }
      _uw_hot_move();
      if (  !hot_u->fun_v
         || (orc_h && !sat_u->orc_h)
         || !_uw_hot_fit(hot_u, ned_d)
         || !_uw_hot_open(hot_u->mem_v, &hot_u->mec_d, mem_d, UW_HOT_MAP) )
      {
        u3z(get);
        return 2;
      }
    }
#endif
    wasm3_runtime->userdata = sat_u;  //  for _uw_compile_hook
    sat_u->rec_t = laz_t;

    // make sure to not touch BoxArena
    m3_SetAllocators(_calloc_bail, _free_bail, _realloc_bail);
    m3_SetTransientAllocators(_calloc_code, _free_code, _realloc_code);
    m3_SetMemoryAllocators(_calloc_bail, _free_bail, _realloc_bail);

    jmp_buf esc;
    CodeArena->esc_u = &esc;
    c3_i jmp_i;

    while (1)
    {
      wasm3_runtime->base_transient = CodeArena->buf_y;
      
      if (0 == (jmp_i = setjmp(esc)))
      {
        for (c3_h i = 0; i < n_imports; i++)
        {
          M3Function f = wasm3_module->functions[i];
          const char* mod  = f.import.moduleUtf8;
          const char* name = f.import.fieldUtf8;

          result = m3_LinkRawFunctionEx(
            wasm3_module, mod, name,
            NULL, &_link_wasm_with_arrow_map,
            sat_u
          );

          if (result)
          {
            fprintf(stderr, ERR("link error: %s"), result);
            return u3m_bail(c3__fail);
          }
        }

        if ( !laz_t )
        {
          result = m3_CompileModule(wasm3_module);
        }
        else
        {
          //  rebuild the code of a suspended computation
          //
          c3_h ord_h;
          result = m3Err_none;
          for (c3_h i = 0; !result && (i < (c3_h)ord_num); i++)
          {
            ord_h = 0;
            u3r_bytes(4 * i, 4, (c3_y*)&ord_h, ord_dat);
            if (  (ord_h >= wasm3_module->numFunctions)
               || wasm3_module->functions[ord_h].compiled )
            {
              return u3m_bail(c3__fail);
            }
            result = CompileFunction(&wasm3_module->functions[ord_h]);
          }
        }
        if (result)
        {
          fprintf(stderr, ERR("compilation error: %s"), result);
          return u3m_bail(c3__fail);
        }

        break;
      }
      else
      {
#if UW_HOT
        if ( hot_u && (jmp_i == c3__meme) )
        {
          u3z(get);
          return 2;
        }
#endif
        if ( (jmp_i == c3__code) && laz_t )
        {
          //  the lazy arena is too small even to set up (import stubs, the
          //  code of a suspended computation). start over from the saved
          //  state with twice the room
          //
          c3_h big_h = CodeArena->siz_h;
          if ( big_h >= UW_CODE_MAX )
          {
            return u3m_bail(c3__fail);
          }
          _uw_order_free(sat_u);
          _uw_arena_free(CodeArena);
          _uw_arena_free(BoxArena);
          return _get_state(hint, seed, sat_u, big_h * 2, get, NULL, 0);
        }
        else if (jmp_i == c3__code)
        {
          _uw_arena_grow(CodeArena);
        }
        else
        {
          return u3m_bail(c3__fail);
        }
        continue;
      }
    }
#if UW_HOT
    if ( hot_u )
    {
      //  built: from here on the call is running, and there is no way back
      //
      CodeArena->esc_u = NULL;
    }
#endif

    if ( laz_t )
    {
      if (  ord_t
         && (  ((c3_h)ord_num != sat_u->orn_h)
            || ((c3_d)ord_use != (c3_d)(CodeArena->nex_y - CodeArena->buf_y)) ) )
      {
        //  the rebuilt code is not laid out like the code the computation
        //  was suspended in: its saved positions cannot be trusted.
        //  drop this state, the caller recomputes it from the seed
        //
        fprintf(stderr, WUT("suspended code layout mismatch, recomputing"));
        _uw_order_free(sat_u);
        sat_u->laz_t = 0;
        _uw_arena_free(CodeArena);
        _uw_arena_free(BoxArena);
        u3z(get);
        return 0;
      }
      //  from here on code is compiled while wasm runs: never move it
      //
      CodeArena->laz_t = 1;
    }

    {
      sat_u->yil_previous = u3k(yil_previous);
      sat_u->queue = u3k(queue);
      sat_u->wasm_module = wasm3_module;
      sat_u->lia_shop = u3k(lia_shop);
      sat_u->acc = u3k(acc);
      // sat_u->map to be filled afterwards
      // sat_u->match same
      // sat_u->resolution same
      sat_u->arrow_yil = u3_none;
      sat_u->susp_list = u3k(susp_list);
      M3MemoryHeader* mem;
#if UW_HOT
      if ( hot_u )
      {
        mem = hot_u->mem_v;   //  made usable above
      }
      else
#endif
      {
        mem = u3a_malloc(len_buf_h + sizeof(M3MemoryHeader));
      }
      mem->runtime = wasm3_runtime;
      mem->maxStack = BoxArena->buf_y + stk_off_h;
      mem->length = len_buf_h;
      u3r_bytes(0, len_buf_h, (u8*)(mem + 1), q_mem_buffer);
      wasm3_runtime->memory.mallocated = mem;
    }

    u3z(get);

    return 1;
  }
}

//  arguments RETAINED, returned yield transfered.
//  transfers sat_u->yil_previous if it is returned, and replaces
//  the struct value with u3_none
static u3_noun
_apply_diff(u3_noun input_tag, u3_noun p_input, lia_state* sat_u)
{
  m3_SetAllocators(_calloc_bail, _free_bail, _realloc_bail);
  if (sat_u->laz_t)
  {
    m3_SetTransientAllocators(_calloc_code, _free_code, _realloc_code);
  }
  else
  {
    m3_SetTransientAllocators(_calloc_bail, _free_bail, _realloc_bail);
  }
#if UW_HOT
  if ( sat_u->hot_v )
  {
    m3_SetMemoryAllocators(_uw_hot_calloc, _uw_hot_mfree, _uw_hot_realloc);
  }
  else
#endif
  {
    m3_SetMemoryAllocators(u3a_calloc, u3a_free, u3a_realloc);
  }

  if (input_tag == c3y)
  {
    if (sat_u->wasm_module->runtime->edge_suspend)
    {
      //  appended new script but the computation is still suspended:
      //  add script to queue, return previous yield
      if (sat_u->yil_previous == u3_none)
      {
        return u3m_bail(c3__fail);
      }
      sat_u->queue = u3kb_weld(sat_u->queue, u3nc(u3k(p_input), u3_nul));  // snoc
      u3_noun yil = sat_u->yil_previous;
      sat_u->yil_previous = u3_none;
      return yil;
    }
    else
    {
      return _reduce_monad(u3k(p_input), sat_u);
    }
  }
  else
  {
    if (!sat_u->wasm_module->runtime->edge_suspend)
    {
      //  appended external call resolution but no block to resolve:
      //  snoc result to shop, return previous yield
      if (sat_u->yil_previous == u3_none)
      {
        return u3m_bail(c3__fail);
      }
      sat_u->lia_shop = u3kb_weld(sat_u->lia_shop, u3nc(u3k(p_input), u3_nul));  // snoc
      u3_noun yil = sat_u->yil_previous;
      sat_u->yil_previous = u3_none;
      return yil;
    }
    // else resume
    IM3Runtime run_u = sat_u->wasm_module->runtime;
    run_u->resume_external = _resume_callback;
    run_u->userdata_resume = sat_u;
    if (sat_u->resolution != u3_none)
    {
      return u3m_bail(c3__fail);
    }
    sat_u->resolution = u3nc(0, u3k(p_input));
    M3Result result = m3_Resume(run_u);
    u3_noun yil;
    if (result == m3Err_ComputationBlock)
    {
      yil = sat_u->resolution;
      sat_u->resolution = u3_none;
      if (yil == u3_none)
      {
        yil = sat_u->arrow_yil;
        sat_u->arrow_yil = u3_none;
        if (yil == u3_none)
        {
          return u3m_bail(c3__fail);
        }
      }
    }
    else if (_deterministic_trap(result))
    {
      fprintf(stderr, WUT("function call trapped: %s"), result);  // XX get name of entry function?
      yil = u3nc(2, 0);
    }
    else if (result == m3Err_functionImportMissing)
    {
      return u3m_bail(c3__exit);
    }
    else if (result)
    {
      fprintf(stderr, ERR("resumption failed: %s"), result);
      return u3m_bail(c3__fail);
    }
    else
    {
      yil = sat_u->resolution;
      sat_u->resolution = u3_none;
      if (yil == u3_none)
      {
        return u3m_bail(c3__fail);
      }

      if (sat_u->queue != u3_none)
      {
        while (u3h(yil) == 0 && sat_u->queue != u3_nul)
        {
          u3z(yil);
          u3_weak deferred_script = _pop_list(&sat_u->queue);
          if ( u3_none == deferred_script ) return u3m_bail(c3__fail);
          yil = _reduce_monad(deferred_script, sat_u);
        }
      }
    }

    return yil;
  }
}

// try to save new state, replacing old state with a tombstone value
// frees wasm3 memory buffer, releases arenas
// RETAINS arguments, transfers sat_u->lia_shop/susp_list/queue and
// replaces them with u3_none if save is succesful
static void
_move_state(
  lia_state* sat_u,
  u3_noun seed_old,
  u3_noun seed_new,
  u3_noun hint,
  u3_noun yil)
{
  //  suspended with lazily compiled code that outgrew the arena and is in
  //  pieces (the caller could not make it fit): it cannot be rebuilt, so it
  //  is not kept. the next call recomputes from the seed. nor is one kept
  //  inside +mice, where the uw_ord_m cache is not used (see _get_state),
  //  nor one with more code than an ordinary load has room to rebuild: a
  //  live instance has room for more than that
  //
  c3_t big_t = 0;
#if UW_HOT
  big_t =  sat_u->hot_v
        && (  (c3_d)(CodeArena->nex_y - CodeArena->buf_y) + (1 << 16)
            > (c3_d)UW_CODE_MAX );
#endif
  c3_t los_t =  sat_u->laz_t
             && (CodeArena->chk_w || sat_u->cas_t || big_t)
             && sat_u->wasm_module->runtime->edge_suspend;

  if ( (c3__oust == hint)
      || (2 == u3h(yil))
      || (c3__rand == hint && 0 == u3h(yil))
      || los_t
  )
  {
    u3z(u3z_save_m(u3z_memo_keep, uw_run_m, seed_old, u3_nul));
    if ( sat_u->ork_t && !sat_u->cas_t )
    {
      u3z(u3z_save_m(u3z_memo_keep, uw_ord_m, seed_old, u3_nul));
    }
#if UW_HOT
    if ( sat_u->hot_v )
    {
      //  nothing was saved, so there is nothing this instance is the live
      //  form of
      //
      _uw_hot_free((uw_hot*)sat_u->hot_v);
      return;
    }
#endif
    IM3Runtime run_u = sat_u->wasm_module->runtime;
    M3MemoryHeader* mem_u = run_u->memory.mallocated;
    u3a_free(mem_u);
    _uw_order_free(sat_u);
    _uw_arena_free(CodeArena);
    _uw_arena_free(BoxArena);
    return;
  }

  IM3Runtime run_u = sat_u->wasm_module->runtime;
  M3MemoryHeader* mem_u = run_u->memory.mallocated;
  c3_h stk_off_h = (u8*)mem_u->maxStack - BoxArena->buf_y;
  if (u3a_direct_max_h < stk_off_h)
  {
    u3m_bail(c3__fail);
  }

  c3_w len_buf_w = mem_u->length;
  if (u3a_direct_max_h < len_buf_w)
  {
    u3m_bail(c3__fail);
  }

  u3_atom q_buf = u3i_bytes(_uw_trim((c3_y*)(mem_u + 1), len_buf_w),
                            (c3_y*)(mem_u + 1));

  uw_hot* hot_u = sat_u->hot_v;
  if ( !hot_u )
  {
    u3a_free(mem_u);
  }

  //  suspended with lazily compiled code: save what it takes to rebuild it
  //
  u3_noun ord = u3_none;
  if ( sat_u->laz_t && run_u->edge_suspend )
  {
    c3_d use_d = (c3_d)(CodeArena->nex_y - CodeArena->buf_y);
    if ( u3a_direct_max_h < use_d )
    {
      u3m_bail(c3__fail);
    }
    ord = u3nt(sat_u->orn_h,
               u3i_bytes((c3_w)sat_u->orn_h * 4, (c3_y*)sat_u->ord_h),
               (c3_h)use_d);
  }

#if UW_HOT
  //  a live instance stays as it is: its image is copied out, not handed
  //  over. storing the image turns its pointers into offsets and drops the
  //  ones into code and memory, so remember those, store, copy, and put
  //  everything back.
  //
  IM3Module       mod_u = sat_u->wasm_module;
  IM3Environment  env_u = run_u->environment;
  M3Function*     fun_u = mod_u->functions;
  c3_w            fun_w = mod_u->numFunctions;
  IM3CodePage     pop_u = run_u->pagesOpen;
  IM3CodePage     pfu_u = run_u->pagesFull;
  IM3CodePage     prl_u = env_u->pagesReleased;
  void*           usr_v = run_u->userdata;
  if ( hot_u )
  {
    for (c3_w i = 0; i < fun_w; i++)
    {
      hot_u->fun_v[2 * i]     = (void*)fun_u[i].compiled;
      hot_u->fun_v[2 * i + 1] = (void*)fun_u[i].constants;
    }
  }
  else
#endif
  {
    _uw_order_free(sat_u);
  }

  m3_RewritePointersRuntime(run_u, BoxArena->buf_y, 1 /*is_store*/);
  c3_h run_off_h = (c3_y*)run_u - BoxArena->buf_y;
  if (u3a_direct_max_h < run_off_h)
  {
    u3m_bail(c3__fail);
  }
  
  if ( !hot_u )
  {
    _uw_arena_free(CodeArena);
  }

  //  a freshly instantiated arena has headroom it will never use again:
  //  nothing allocates from it once the state is loaded back. record only
  //  the bytes in use, so later loads and saves do not touch the rest.
  //  (a loaded arena has made no allocations and is already exact.)
  //
  c3_h box_use_h = (c3_h)(BoxArena->nex_y - BoxArena->buf_y);
  c3_h box_len_h = box_use_h ? c3_min(box_use_h, BoxArena->siz_h)
                             : BoxArena->siz_h;
  if (u3a_direct_max_h < box_len_h)
  {
    u3m_bail(c3__fail);
  }

  c3_y pad_y = BoxArena->pad_y;
  u3_atom q_box;

#if UW_HOT
  if ( hot_u )
  {
    //  the image, then the id that ties this saved state to the instance
    //
    //  (not zeroed first: all of it is written below, but for what
    //  pads the last word)
    //
    u3i_slab sab_u;
    u3i_slab_bare(&sab_u, 3, (c3_d)box_len_h + 16);
    sab_u.buf_w[sab_u.len_w - 1] = 0;
    memcpy(sab_u.buf_y, BoxArena->buf_y, box_len_h);
    hot_u->idh_d = _uw_hot_non_d;   //  set before the instance was taken
    hot_u->idl_d = ++_uw_hot_seq_d;
    memcpy(sab_u.buf_y + box_len_h,     &hot_u->idl_d, 8);
    memcpy(sab_u.buf_y + box_len_h + 8, &hot_u->idh_d, 8);
    q_box = u3i_slab_mint(&sab_u);
    pad_y = 0;

    run_u->base = BoxArena->buf_y;
    run_u->base_transient = CodeArena->buf_y;
    m3_RewritePointersRuntime(run_u, BoxArena->buf_y, 0 /*is_store*/);
    for (c3_w i = 0; i < fun_w; i++)
    {
      fun_u[i].compiled  = (pc_t)hot_u->fun_v[2 * i];
      fun_u[i].constants = hot_u->fun_v[2 * i + 1];
    }
    run_u->pagesOpen = pop_u;
    run_u->pagesFull = pfu_u;
    env_u->pagesReleased = prl_u;
    run_u->userdata = usr_v;
    run_u->memory.mallocated = mem_u;
  }
  else
#endif
  {
    q_box = u3i_slab_mint(&BoxArena->sab_u);
    BoxArena->ini_t = 0;
  }

  u3_noun stash = uw_octo(
    u3k(yil),
    sat_u->queue,
    u3nc(u3nc(box_len_h, q_box), pad_y),
    u3nc(u3nc(len_buf_w, q_buf), stk_off_h),
    (u3_none == ord) ? run_off_h : u3nc(run_off_h, ord),
    sat_u->lia_shop,
    u3k(sat_u->acc), // accumulator will be returned
    sat_u->susp_list
  );
  sat_u->lia_shop = u3_none;
  sat_u->susp_list = u3_none;
  sat_u->queue = u3_none;

  u3z(u3z_save_m(u3z_memo_keep, uw_run_m, seed_old, u3_nul));
  if ( sat_u->ork_t && !sat_u->cas_t )
  {
    u3z(u3z_save_m(u3z_memo_keep, uw_ord_m, seed_old, u3_nul));
  }

  u3z(u3z_save_m(u3z_memo_keep,
                 (u3_none == ord) ? uw_run_m : uw_ord_m,
                 seed_new, stash));
}

u3_weak
u3we_lia_run_v1(u3_noun cor)
{
#ifndef URWASM_STATEFUL
  return u3_none;
#else

  u3_noun hint = u3at(u3x_sam_7, cor);
  if (c3__none == hint)
  {
    return u3_none;
  }

  // strand: save %1, delete in other cases
  c3_t rand_t = (c3__rand == hint);
  
  // agent: always save
  c3_t gent_t = (c3__gent == hint);

  // oust: don't save
  c3_t oust_t = (c3__oust == hint);
  
  //  omit: run statelessly
  c3_t omit_t = !(rand_t || gent_t || oust_t);

  #ifdef URWASM_SUBROAD

  //  enter subroad, 4MB safety buffer
  u3m_hate(1 << 20);

  #endif

  u3_noun ctx = u3at(RUN_CTX, cor);
  u3r_mug(ctx);
    
  u3_noun input = u3at(u3x_sam_2, cor);
  u3_noun seed = u3at(u3x_sam_6, cor);
  
  //  everything below depends only on the context, so compute it once
  //
  u3_noun try_gate_inner;
  match_data_struct match;
  //  inside +mice (u3a_flag_cash) the persistent cache is harvested and
  //  returned to Hoon, so neither read it (a hit is copied into the
  //  harvested road) nor add to it there
  //
  c3_t    mem_t = !(u3R->how.fag_w & u3a_flag_cash);
  u3_weak mat_get = mem_t ? u3z_find_m(u3z_memo_keep, uw_mat_m, ctx) : u3_none;
  if ( u3_none != mat_get )
  {
    u3_noun* mat_u[UW_MATCH_LEN] = UW_MATCH_FIELDS(&match);
    u3_noun  lit = mat_get;
    for (c3_w i = 0; i < UW_MATCH_LEN; i++)
    {
      *mat_u[i] = u3k(u3h(lit));
      lit = u3t(lit);
    }
    try_gate_inner = u3k(lit);
    u3z(mat_get);
  }
  else
  {
    u3_noun runnable = uw_kick_nock(u3k(ctx), AX_RUNNABLE);
    u3_noun arrows   = KICK1(uw_kick_nock(u3k(ctx), AX_ARROWS));

    u3_noun try_gate = uw_kick_nock(u3k(runnable), AX_TRY);
    try_gate_inner = KICK1(try_gate);

    u3_noun call_script         = KICK1(uw_kick_nock(u3k(arrows), AX_CALL));  
    u3_noun memread_script      = KICK1(uw_kick_nock(u3k(arrows), AX_MEMREAD));  
    u3_noun memwrite_script     = KICK1(uw_kick_nock(u3k(arrows), AX_MEMWRITE));  
    u3_noun call_ext_script     = KICK1(uw_kick_nock(u3k(arrows), AX_CALL_EXT));
    u3_noun global_set_script   = KICK1(uw_kick_nock(u3k(arrows), AX_GLOBAL_SET));
    u3_noun global_get_script   = KICK1(uw_kick_nock(u3k(arrows), AX_GLOBAL_GET));
    u3_noun mem_grow_script     = KICK1(uw_kick_nock(u3k(arrows), AX_MEM_GROW));
    u3_noun mem_size_script     =       uw_kick_nock(u3k(arrows), AX_MEM_SIZE);
    u3_noun get_acc_script      =       uw_kick_nock(u3k(arrows), AX_GET_ACC);
    u3_noun set_acc_script      = KICK1(uw_kick_nock(u3k(arrows), AX_SET_ACC));
    u3_noun get_all_glob_script =       uw_kick_nock(u3k(arrows), AX_GET_ALL_GLOB);
    u3_noun set_all_glob_script = KICK1(uw_kick_nock(    arrows,  AX_SET_ALL_GLOB));

    u3_noun try_script    = KICK1(u3k(try_gate_inner));
    u3_noun catch_script  = KICK2(uw_kick_nock(u3k(runnable), AX_CATCH));
    u3_noun return_script = KICK1(uw_kick_nock(u3k(runnable), AX_RETURN));
    u3_noun fail_script =         uw_kick_nock(    runnable,  AX_FAIL);
  
    u3_noun call_bat = u3k(u3h(call_script));
    u3_noun memread_bat = u3k(u3h(memread_script));
    u3_noun memwrite_bat = u3k(u3h(memwrite_script));
    u3_noun call_ext_bat = u3k(u3h(call_ext_script));
    u3_noun try_bat = u3k(u3h(try_script));
    u3_noun catch_bat = u3k(u3h(catch_script));
    u3_noun return_bat = u3k(u3h(return_script));
    u3_noun fail_bat = u3k(u3h(fail_script));
    u3_noun global_set_bat = u3k(u3h(global_set_script));
    u3_noun global_get_bat = u3k(u3h(global_get_script));
    u3_noun mem_grow_bat = u3k(u3h(mem_grow_script));
    u3_noun mem_size_bat = u3k(u3h(mem_size_script));
    u3_noun get_acc_bat = u3k(u3h(get_acc_script));
    u3_noun set_acc_bat = u3k(u3h(set_acc_script));
    u3_noun get_all_glob_bat = u3k(u3h(get_all_glob_script));
    u3_noun set_all_glob_bat = u3k(u3h(set_all_glob_script));

    u3_noun call_ctx = u3k(u3at(ARROW_CTX, call_script));
    u3_noun memread_ctx = u3k(u3at(ARROW_CTX, memread_script));
    u3_noun memwrite_ctx = u3k(u3at(ARROW_CTX, memwrite_script));
    u3_noun global_set_ctx = u3k(u3at(ARROW_CTX, global_set_script));
    u3_noun global_get_ctx = u3k(u3at(ARROW_CTX, global_get_script));
    u3_noun mem_grow_ctx = u3k(u3at(ARROW_CTX, mem_grow_script));
    u3_noun mem_size_ctx = u3k(u3at(MONAD_CTX, mem_size_script));
    u3_noun get_all_glob_ctx = u3k(u3at(MONAD_CTX, get_all_glob_script));
    u3_noun set_all_glob_ctx = u3k(u3at(ARROW_CTX, set_all_glob_script));

    u3z(call_script);
    u3z(memread_script);
    u3z(memwrite_script);
    u3z(call_ext_script);
    u3z(try_script);
    u3z(catch_script);
    u3z(return_script);
    u3z(fail_script);
    u3z(global_set_script);
    u3z(global_get_script);
    u3z(mem_grow_script);
    u3z(mem_size_script);
    u3z(get_acc_script);
    u3z(set_acc_script);
    u3z(get_all_glob_script);
    u3z(set_all_glob_script);
  
    match = (match_data_struct){
      call_bat,
      memread_bat,
      memwrite_bat,
      call_ext_bat,
      try_bat,
      catch_bat,
      return_bat,
      fail_bat,
      global_set_bat,
      global_get_bat,
      mem_grow_bat,
      mem_size_bat,
      get_acc_bat,
      set_acc_bat,
      get_all_glob_bat,
      set_all_glob_bat,
    //
      call_ctx,
      memread_ctx,
      memwrite_ctx,
      global_set_ctx,
      global_get_ctx,
      mem_grow_ctx,
      mem_size_ctx,
      get_all_glob_ctx,
      set_all_glob_ctx,
    };

    if ( mem_t )
    {
      u3_noun* mat_u[UW_MATCH_LEN] = UW_MATCH_FIELDS(&match);
      u3_noun  val = u3k(try_gate_inner);
      for (c3_w i = UW_MATCH_LEN; i > 0; i--)
      {
        val = u3nc(u3k(*mat_u[i - 1]), val);
      }
      //  u3z_save_m hands back our own reference
      u3z(u3z_save_m(u3z_memo_keep, uw_mat_m, ctx, val));
    }
  }

  u3_noun seed_new;  
  u3_noun input_tag, p_input;
  u3x_cell(input, &input_tag, &p_input);

  if (input_tag == c3y)
  {
    u3_noun p_input_gate = u3nt(u3nc(0, 7), 0, u3k(p_input));  //  =>(p.input |=(* +>))
    u3_noun past_new = uw_slam_nock(
      u3k(try_gate_inner),
      u3nc(
        u3k(u3at(seed_past, seed)),
        p_input_gate
      )
    );
    seed_new = u3nq(
      u3k(u3at(seed_module, seed)),
      past_new,
      u3k(u3at(seed_shop, seed)),
      u3k(u3at(seed_import, seed))
    );
  }
  else if (input_tag == c3n)
  {
    seed_new = u3nq(
      u3k(u3at(seed_module, seed)),
      u3k(u3at(seed_past, seed)),
      u3nc(u3k(p_input), u3k(u3at(seed_shop, seed))),
      u3k(u3at(seed_import, seed))
    );
  }
  else
  {
    return u3m_bail(c3__fail);
  }


  //  the state of this call lives on our stack, or in a live instance
  //
  lia_state  sat_s;
  lia_state* sat_p = &sat_s;
# define sat (*sat_p)
  sat.rec_t = 0;
  sat.ord_h = NULL;
  sat.orn_h = sat.orc_h = 0;
  sat.ork_t = 0;
  sat.cas_t = !!(u3R->how.fag_w & u3a_flag_cash);
  sat.hot_v = NULL;

  BoxArena = &sat.box_arena;
  CodeArena = &sat.code_arena;

  //  live instance, if this call runs on one. while it does, a bail must
  //  not leave it behind half changed: catch it here, drop the instance,
  //  and send the bail on its way.
  //
  uw_hot* volatile  hot_u = NULL;
  uw_hot*           hot_prev_u = NULL;
  __typeof__(u3R->esc)  hot_esc_u;
  u3_noun           hot_why;

  u3_noun yil;
  if (!omit_t)
  {
    sat.is_stateful = 1;
    sat.laz_t = 0;
    m3_SetCompileHook(_uw_compile_hook);
    c3_w mug_w = u3r_mug(u3at(seed_module, seed));
    c3_h siz_h = (_uw_code_u[mug_w & 255].mug_w == mug_w)
               ? _uw_code_u[mug_w & 255].siz_h
               : 0;
    //  keep our own reference to the saved state: a nested run:wasm on the
    //  same seed (from an import) may replace it in the cache with a
    //  tombstone, and the redo below must load the same state again
    //
    c3_t    ork_t = 0;
    c3_t    liv_t = 0;
    u3_weak sav = _find_state(seed, &ork_t);
    sat.ork_t = ork_t;

#if UW_HOT
    hot_prev_u = _uw_hot_cur;
    if ( !_uw_hot_non_d )
    {
      //  the per process part of every id. it must not repeat across
      //  restarts, or a saved state could match an instance it is not:
      //  without real entropy, no instances are kept
      //
      c3_d rad_d;
      if ( 0 == ent_getentropy(&rad_d, sizeof(rad_d)) )
      {
        _uw_hot_non_d = rad_d | ((c3_d)1 << 63);
      }
    }
    if (  !sat.cas_t && !oust_t
       && (u3_none != sav) && (c3y == u3du(sav)) )
    {
      u3_noun p_box, q_box, pad_box, p_mem;
      if (  (c3y == u3r_mean(sav, {56, &p_box}, {57, &q_box}, {29, &pad_box},
                                  {120, &p_mem}))
         && (c3y == u3a_is_cat(p_box)) && (c3y == u3a_is_cat(pad_box))
         && (c3y == u3ud(q_box))
         && (c3y == u3a_is_cat(p_mem)) && ((c3_d)p_mem <= UW_HOT_MEM)
         && _uw_hot_non_d )
      {
        c3_d id_d[2] = {0, 0};
        u3r_bytes(pad_box + p_box, 16, (c3_y*)id_d, q_box);
        uw_hot* got_u = _uw_hot_find(id_d[1], id_d[0]);
        if ( got_u )
        {
          liv_t = 1;
          got_u->sat_y = 2;   //  one store: no signal can split it
        }
        else
        {
          //  held together, so that a signal cannot leave a slot built but
          //  not yet marked running, where nothing would release it
          //
          _uw_hot_hold();
          got_u = _uw_hot_take((c3_d)p_box + (c3_d)p_mem);  //  at least
          if ( got_u && !_uw_hot_room(got_u, (c3_h)p_box) )
          {
            got_u = NULL;   //  no room to keep it: run the ordinary way
          }
          if ( got_u )
          {
            memset(&got_u->sat_u, 0, sizeof(lia_state));
            got_u->sat_y = 2;
          }
          _uw_hot_move();
        }
        if ( got_u )
        {
          got_u->idh_d = got_u->idl_d = 0;
          got_u->use_d = ++_uw_hot_seq_d;
          sat_p = &got_u->sat_u;
          sat.hot_v = got_u;
          sat.is_stateful = 1;
          sat.ork_t = ork_t;
          sat.cas_t = 0;
          BoxArena = &sat.box_arena;
          CodeArena = &sat.code_arena;
          _uw_hot_cur = got_u;
          memcpy(&hot_esc_u, &u3R->esc, sizeof(hot_esc_u));
          hot_u = got_u;
        }
      }
    }
    if ( hot_u )
    {
      if ( uw_trap(hot_why) )
      {
        //  armed
      }
      else
      {
        //  a bail came through while the instance was in use
        //
        memcpy(&u3R->esc, &hot_esc_u, sizeof(hot_esc_u));
        _uw_hot_cur = hot_prev_u;
        if ( hot_u ) _uw_hot_free(hot_u);
        uw_escape(hot_why);
      }
    }
#endif

    c3_y    hit_t = _get_state(hint, seed, &sat, siz_h,
                               (u3_none == sav) ? u3_none : u3k(sav),
                               hot_u, liv_t);
#if UW_HOT
    if ( (1 != hit_t) && hot_u )
    {
      //  the saved state would not load here: back to the stack, to load
      //  it the ordinary way (2) or recompute it (0)
      //
      uw_hot* bad_u = hot_u;
      hot_u = NULL;
      memcpy(&u3R->esc, &hot_esc_u, sizeof(hot_esc_u));
      _uw_hot_cur = hot_prev_u;
      _uw_hot_free(bad_u);
      sat_p = &sat_s;
      sat.hot_v = NULL;
      sat.ork_t = ork_t;
      BoxArena = &sat.box_arena;
      CodeArena = &sat.code_arena;
      if ( 2 == hit_t )
      {
        hit_t = _get_state(hint, seed, &sat, siz_h, u3k(sav), NULL, 0);
      }
    }
#endif
    if ( hit_t )
    {
      sat.map = u3t(u3at(seed_import, seed));
      sat.match = &match;
      sat.resolution = u3_none;
      yil = _apply_diff(input_tag, p_input, &sat);

      if ( sat.laz_t && !sat.hot_v )
      {
        //  remember how much room this module's code took. let the size
        //  come back down after lighter calls: a call that needs more just
        //  spills, which only costs a redo if it also ends suspended
        //
        c3_h old_h = (_uw_code_u[mug_w & 255].mug_w == mug_w)
                   ? _uw_code_u[mug_w & 255].siz_h
                   : UW_CODE_MIN;
        siz_h = _uw_code_size(CodeArena->tot_d + (CodeArena->tot_d >> 2));
        _uw_code_u[mug_w & 255].mug_w = mug_w;
        _uw_code_u[mug_w & 255].siz_h = c3_max(siz_h, old_h / 2);
      }

      if (  sat.laz_t && !oust_t
         && CodeArena->chk_w
         && (siz_h > CodeArena->siz_h)
         && sat.wasm_module->runtime->edge_suspend )
      {
        //  the call ended suspended, and its code outgrew the arena and is
        //  in pieces: positions in it could not be rebuilt on the next
        //  load. discard this attempt and redo it in an arena that fits.
        //
        u3z(yil);
        u3z(sat.lia_shop);
        u3z(sat.susp_list);
        u3z(sat.yil_previous);
        u3z(sat.queue);
        u3z(sat.acc);
        u3a_free(sat.wasm_module->runtime->memory.mallocated);
        _uw_order_free(&sat);
        _uw_arena_free(CodeArena);
        _uw_arena_free(BoxArena);

        if ( !_get_state(hint, seed, &sat, siz_h, u3k(sav), NULL, 0) )
        {
          return u3m_bail(c3__fail);
        }
        sat.map = u3t(u3at(seed_import, seed));
        sat.match = &match;
        sat.resolution = u3_none;
        yil = _apply_diff(input_tag, p_input, &sat);
      }
    }
    else
    { // instantiate state with retries
      sat.laz_t = 0;
      u3_noun octs = u3at(seed_module, seed_new);
      u3_noun p_octs, q_octs;
      u3x_cell(octs, &p_octs, &q_octs);
      c3_w bin_len_w = (c3y == u3a_is_cat(p_octs)) ? p_octs
                                                   : u3m_bail(c3__fail);
      c3_y* bin_y;
      M3Result result;
      IM3Environment wasm3_env;
      IM3Runtime wasm3_runtime = NULL;
      IM3Module wasm3_module;

      _uw_arena_init(CodeArena);
      _uw_arena_init(BoxArena);

      m3_SetAllocators(_calloc_box, _free_box, _realloc_box);
      m3_SetTransientAllocators(_calloc_code, _free_code, _realloc_code);
      m3_SetMemoryAllocators(u3a_calloc, u3a_free, u3a_realloc);
      jmp_buf esc;
      CodeArena->esc_u = BoxArena->esc_u = &esc;
      c3_i jmp_i;

      while (1)
      {
        if (0 == (jmp_i = setjmp(esc)))
        {
          bin_y = _calloc_box(bin_len_w, 1);
          u3r_bytes(0, bin_len_w, bin_y, u3x_atom(q_octs));

          wasm3_env = m3_NewEnvironment();
          if (!wasm3_env)
          {
            fprintf(stderr, ERR("env is null"));
            return u3m_bail(c3__fail);
          }

          wasm3_runtime = m3_NewRuntime(
            wasm3_env,
            1 << 21,
            NULL,
            1 /* suspend */
          );
          if (!wasm3_runtime)
          {
            fprintf(stderr, ERR("runtime is null"));
            return u3m_bail(c3__fail);
          }

          result = m3_ParseModule(wasm3_env, &wasm3_module, bin_y, bin_len_w);
          if (result)
          {
            fprintf(stderr, ERR("parse binary error: %s"), result);
            return u3m_bail(c3__fail);
          }

          result = m3_LoadModule(wasm3_runtime, wasm3_module);
          if (result)
          {
            fprintf(stderr, ERR("load module error: %s"), result);
            return u3m_bail(c3__fail);
          }

          result = m3_ValidateModule(wasm3_module);
          if (result)
          {
            fprintf(stderr, ERR("validation error: %s"), result); 
            return u3m_bail(c3__fail);
          }

          c3_h n_imports = wasm3_module->numFuncImports;
          u3_noun lia_shop = u3at(seed_shop, seed_new);
          u3_noun import = u3at(seed_import, seed_new);
          
          u3_noun acc, map;
          u3x_cell(import, &acc, &map);
          {
            sat.yil_previous = u3_none;
            sat.queue = u3_nul;
            sat.wasm_module = wasm3_module;
            sat.lia_shop = u3qb_flop(lia_shop);
            sat.acc = u3k(acc);
            sat.map = map;
            sat.match = &match;
            sat.arrow_yil = u3_none;
            sat.susp_list = u3_nul;
            sat.resolution = u3_none;
          }

          for (c3_h i = 0; i < n_imports; i++)
          {
            M3Function f = wasm3_module->functions[i];
            const char* mod  = f.import.moduleUtf8;
            const char* name = f.import.fieldUtf8;

            result = m3_LinkRawFunctionEx(
              wasm3_module, mod, name,
              NULL, &_link_wasm_with_arrow_map,
              &sat
            );

            if (result)
            {
              fprintf(stderr, ERR("link error: %s"), result);
              return u3m_bail(c3__fail);
            }
          }

          result = m3_CompileModule(wasm3_module);
          if (result)
          {
            fprintf(stderr, ERR("compilation error: %s"), result);
            return u3m_bail(c3__fail);
          }

          break;
        }
        else
        {
          // escaped, grow arena and retry
          if (wasm3_runtime)
          {
            u3a_free(wasm3_runtime->memory.mallocated);
          }

          if (jmp_i == c3__box)
          {
            _uw_arena_grow(BoxArena);
            _uw_arena_reset(CodeArena);
          }
          else if (jmp_i == c3__code)
          {
            _uw_arena_grow(CodeArena);
            _uw_arena_reset(BoxArena);
          }
          else
          {
            return u3m_bail(c3__fail);
          }

          continue;
        }
      }

      wasm3_runtime->base = BoxArena->buf_y;
      wasm3_runtime->base_transient = CodeArena->buf_y;
      //  sanity check: struct and code allocators should not be used
      //  when running wasm
      m3_SetAllocators(_calloc_bail, _free_bail, _realloc_bail);
      m3_SetTransientAllocators(_calloc_bail, _free_bail, _realloc_bail);

      result = m3_RunStart(wasm3_module);

      if (result == m3Err_ComputationBlock)
      {
        yil = sat.arrow_yil;
        sat.arrow_yil = u3_none;
        if (yil == u3_none)
        {
          return u3m_bail(c3__fail);
        }
      }
      else if (_deterministic_trap(result))
      {
        fprintf(stderr, WUT("start function call trapped: %s"), result);
        yil = u3nc(2, 0);
      }
      else if (result == m3Err_functionImportMissing)
      {
        return u3m_bail(c3__exit);
      }
      else if (result)
      {
        fprintf(stderr, ERR("start function failed: %s"), result);
        return u3m_bail(c3__fail);
      }
      else
      {
        u3_noun monad = u3at(seed_past, seed_new);
        yil = _reduce_monad(u3k(monad), &sat);
      }
    }

    if ( u3_none != sav )
    {
      u3z(sav);
    }
    _move_state(&sat, seed, seed_new, hint, yil);
#if UW_HOT
    if ( hot_u )
    {
      //  saved: stand down the trap, and the instance is ready for the
      //  call that asks for the state just saved (unless it was dropped)
      //
      memcpy(&u3R->esc, &hot_esc_u, sizeof(hot_esc_u));
      _uw_hot_cur = hot_prev_u;
      //  its memory and code may have grown during the call. if it no
      //  longer fits by itself (beside the instances outer calls are
      //  running on), drop it before it makes the others go for nothing.
      //
      //  it is marked ready only once that is settled, and all of it with
      //  the signals held: one that came after the mark and before the
      //  check would leave it ready whatever it grew to (u3we_lia_reap
      //  keeps what is ready), over the budget until the next call
      //
      _uw_hot_hold();
      if ( 2 == hot_u->sat_y )
      {
        c3_w bus_w;
        if (  (_uw_hot_mem(hot_u) > UW_HOT_MEM)
           || (_uw_hot_size(hot_u) + _uw_hot_busy(hot_u, &bus_w) > UW_HOT_ALL) )
        {
          _uw_hot_free(hot_u);
        }
        else
        {
          hot_u->sat_y = 1;
        }
      }
      _uw_hot_trim(NULL, 0);
      _uw_hot_move();
    }
#endif
  }
  else
  {
    sat.is_stateful = 0;
    M3Result result;
    IM3Environment wasm3_env;
    IM3Runtime wasm3_runtime = NULL;
    IM3Module wasm3_module;
    u3_noun p_octs, q_octs;

    u3_noun octs = u3at(seed_module, seed_new);
    u3x_cell(octs, &p_octs, &q_octs);
    c3_w bin_len_w = (c3y == u3a_is_cat(p_octs)) ? p_octs
                                                 : u3m_bail(c3__fail);
    c3_y* bin_y = u3r_bytes_alloc(0, bin_len_w, u3x_atom(q_octs));

    m3_SetAllocators(u3a_calloc, u3a_free, u3a_realloc);
    m3_SetTransientAllocators(u3a_calloc, u3a_free, u3a_realloc);
    m3_SetMemoryAllocators(u3a_calloc, u3a_free, u3a_realloc);

    wasm3_env = m3_NewEnvironment();
    if (!wasm3_env)
    {
      fprintf(stderr, ERR("env is null"));
      return u3m_bail(c3__fail);
    }

    // 2MB stack
    wasm3_runtime = m3_NewRuntime(wasm3_env, 1 << 21, NULL, 0 /* suspend */);
    if (!wasm3_runtime)
    {
      fprintf(stderr, ERR("runtime is null"));
      return u3m_bail(c3__fail);
    }

    //  save the stack to restore it later before calling m3_FreeRuntime
    //  since it is allocated and freed seperately; no need to do it in
    //  stateful code branch since there we will allocate and free
    //  whole arena

    void* stk_u = wasm3_runtime->stack;

    result = m3_ParseModule(wasm3_env, &wasm3_module, bin_y, bin_len_w);
    if (result)
    {
      fprintf(stderr, ERR("parse binary error: %s"), result);
      return u3m_bail(c3__fail);
    }

    result = m3_LoadModule(wasm3_runtime, wasm3_module);
    if (result)
    {
      fprintf(stderr, ERR("load module error: %s"), result);
      return u3m_bail(c3__fail);
    }

    result = m3_ValidateModule(wasm3_module);
    if (result)
    {
      fprintf(stderr, ERR("validation error: %s"), result); 
      return u3m_bail(c3__fail);
    }

    c3_h n_imports = wasm3_module->numFuncImports;
    u3_noun lia_shop = u3at(seed_shop, seed_new);
    u3_noun import = u3at(seed_import, seed_new);

    u3_noun acc, map;
    u3x_cell(import, &acc, &map);
    {
      sat.yil_previous = u3_none;
      sat.queue = u3_none;
      sat.wasm_module = wasm3_module;
      sat.lia_shop = u3qb_flop(lia_shop);
      sat.acc = u3k(acc);
      sat.map = map;
      sat.match = &match;
      sat.arrow_yil = u3_none;
      sat.susp_list = u3_none;
      sat.resolution = u3_none;
    }

    for (c3_h i = 0; i < n_imports; i++)
    {
      M3Function f = wasm3_module->functions[i];
      const char* mod  = f.import.moduleUtf8;
      const char* name = f.import.fieldUtf8;

      result = m3_LinkRawFunctionEx(
        wasm3_module, mod, name,
        NULL, &_link_wasm_with_arrow_map,
        &sat
      );

      if (result)
      {
        fprintf(stderr, ERR("link error: %s"), result);
        return u3m_bail(c3__fail);
      }
    }

    // don't compile module since here we don't care about the ordering
    // of code pages when we don't suspend, the functions will
    // get compiled on call
    //

    result = m3_RunStart(wasm3_module);

    if (result == m3Err_ComputationBlock)
    {
      yil = sat.arrow_yil;
      sat.arrow_yil = u3_none;
      if (yil == u3_none)
      {
        return u3m_bail(c3__fail);
      }
    }
    else if (_deterministic_trap(result))
    {
      fprintf(stderr, WUT("start function call trapped: %s"), result);
      yil = u3nc(2, 0);
    }
    else if (result == m3Err_functionImportMissing)
    {
      return u3m_bail(c3__exit);
    }
    else if (result)
    {
      fprintf(stderr, ERR("start function failed: %s"), result);
      return u3m_bail(c3__fail);
    }
    else
    {
      u3_noun monad = u3at(seed_past, seed_new);
      yil = _reduce_monad(u3k(monad), &sat);
    }

    wasm3_runtime->stack = stk_u;
    m3_FreeRuntime(wasm3_runtime);
    m3_FreeEnvironment(wasm3_env);
    u3a_free(bin_y);
  }

  //  any of these could be u3_none
  //
  {
    u3z(sat.lia_shop);
    u3z(sat.susp_list);
    u3z(sat.yil_previous);
    u3z(sat.queue);
  }

  u3z(try_gate_inner);
  u3z(match.call_bat);
  u3z(match.memread_bat);
  u3z(match.memwrite_bat);
  u3z(match.call_ext_bat);
  u3z(match.try_bat);
  u3z(match.catch_bat);
  u3z(match.return_bat);
  u3z(match.fail_bat);
  u3z(match.global_set_bat);
  u3z(match.global_get_bat);
  u3z(match.mem_grow_bat);
  u3z(match.mem_size_bat);
  u3z(match.get_acc_bat);
  u3z(match.set_acc_bat);
  u3z(match.get_all_glob_bat);
  u3z(match.set_all_glob_bat);

  u3z(match.call_ctx);
  u3z(match.memread_ctx);
  u3z(match.memwrite_ctx);
  u3z(match.global_set_ctx);
  u3z(match.global_get_ctx);
  u3z(match.mem_grow_ctx);
  u3z(match.mem_size_ctx);
  u3z(match.get_all_glob_ctx);
  u3z(match.set_all_glob_ctx);

  #ifdef URWASM_SUBROAD
  //  exit subroad, copying the result
  u3_noun pro = u3m_love(u3nc(u3nc(yil, sat.acc), seed_new));
  #else
  u3_noun pro = u3nc(u3nc(yil, sat.acc), seed_new);
  #endif

  return pro;
# undef sat

#endif // URWASM_STATEFUL
}


u3_weak
u3we_lia_run_once(u3_noun cor)
{
  if (c3__none == u3at(u3x_sam_6, cor))
  {
    return u3_none;
  }

  #ifdef URWASM_SUBROAD
  //  enter subroad, 4MB safety buffer
  u3m_hate(1 << 20);
  #endif

  u3_noun ctx = u3at(ONCE_CTX, cor);
  u3r_mug(ctx);

  u3_noun runnable = uw_kick_nock(u3k(ctx), AX_RUNNABLE);
  u3_noun arrows   = KICK1(uw_kick_nock(u3k(ctx), AX_ARROWS));

  u3_noun call_script         = KICK1(uw_kick_nock(u3k(arrows), AX_CALL));  
  u3_noun memread_script      = KICK1(uw_kick_nock(u3k(arrows), AX_MEMREAD));  
  u3_noun memwrite_script     = KICK1(uw_kick_nock(u3k(arrows), AX_MEMWRITE));  
  u3_noun call_ext_script     = KICK1(uw_kick_nock(u3k(arrows), AX_CALL_EXT));
  u3_noun global_set_script   = KICK1(uw_kick_nock(u3k(arrows), AX_GLOBAL_SET));
  u3_noun global_get_script   = KICK1(uw_kick_nock(u3k(arrows), AX_GLOBAL_GET));
  u3_noun mem_grow_script     = KICK1(uw_kick_nock(u3k(arrows), AX_MEM_GROW));
  u3_noun mem_size_script     =       uw_kick_nock(u3k(arrows), AX_MEM_SIZE);
  u3_noun get_acc_script      =       uw_kick_nock(u3k(arrows), AX_GET_ACC);
  u3_noun set_acc_script      = KICK1(uw_kick_nock(u3k(arrows), AX_SET_ACC));
  u3_noun get_all_glob_script =       uw_kick_nock(u3k(arrows), AX_GET_ALL_GLOB);
  u3_noun set_all_glob_script = KICK1(uw_kick_nock(    arrows,  AX_SET_ALL_GLOB));

  u3_noun try_script    = KICK2(uw_kick_nock(u3k(runnable), AX_TRY));  
  u3_noun catch_script  = KICK2(uw_kick_nock(u3k(runnable), AX_CATCH));
  u3_noun return_script = KICK1(uw_kick_nock(u3k(runnable), AX_RETURN));
  u3_noun fail_script =         uw_kick_nock(    runnable,  AX_FAIL);
  
  u3_noun call_bat = u3k(u3h(call_script));
  u3_noun memread_bat = u3k(u3h(memread_script));
  u3_noun memwrite_bat = u3k(u3h(memwrite_script));
  u3_noun call_ext_bat = u3k(u3h(call_ext_script));
  u3_noun try_bat = u3k(u3h(try_script));
  u3_noun catch_bat = u3k(u3h(catch_script));
  u3_noun return_bat = u3k(u3h(return_script));
  u3_noun fail_bat = u3k(u3h(fail_script));
  u3_noun global_set_bat = u3k(u3h(global_set_script));
  u3_noun global_get_bat = u3k(u3h(global_get_script));
  u3_noun mem_grow_bat = u3k(u3h(mem_grow_script));
  u3_noun mem_size_bat = u3k(u3h(mem_size_script));
  u3_noun get_acc_bat = u3k(u3h(get_acc_script));
  u3_noun set_acc_bat = u3k(u3h(set_acc_script));
  u3_noun get_all_glob_bat = u3k(u3h(get_all_glob_script));
  u3_noun set_all_glob_bat = u3k(u3h(set_all_glob_script));

  u3_noun call_ctx = u3k(u3at(ARROW_CTX, call_script));
  u3_noun memread_ctx = u3k(u3at(ARROW_CTX, memread_script));
  u3_noun memwrite_ctx = u3k(u3at(ARROW_CTX, memwrite_script));
  u3_noun global_set_ctx = u3k(u3at(ARROW_CTX, global_set_script));
  u3_noun global_get_ctx = u3k(u3at(ARROW_CTX, global_get_script));
  u3_noun mem_grow_ctx = u3k(u3at(ARROW_CTX, mem_grow_script));
  u3_noun mem_size_ctx = u3k(u3at(MONAD_CTX, mem_size_script));
  u3_noun get_all_glob_ctx = u3k(u3at(MONAD_CTX, get_all_glob_script));
  u3_noun set_all_glob_ctx = u3k(u3at(ARROW_CTX, set_all_glob_script));

  u3z(call_script);
  u3z(memread_script);
  u3z(memwrite_script);
  u3z(call_ext_script);
  u3z(try_script);
  u3z(catch_script);
  u3z(return_script);
  u3z(fail_script);
  u3z(global_set_script);
  u3z(global_get_script);
  u3z(mem_grow_script);
  u3z(mem_size_script);
  u3z(get_acc_script);
  u3z(set_acc_script);
  u3z(get_all_glob_script);
  u3z(set_all_glob_script);
  
  
  match_data_struct match = {
    call_bat,
    memread_bat,
    memwrite_bat,
    call_ext_bat,
    try_bat,
    catch_bat,
    return_bat,
    fail_bat,
    global_set_bat,
    global_get_bat,
    mem_grow_bat,
    mem_size_bat,
    get_acc_bat,
    set_acc_bat,
    get_all_glob_bat,
    set_all_glob_bat,
  //
    call_ctx,
    memread_ctx,
    memwrite_ctx,
    global_set_ctx,
    global_get_ctx,
    mem_grow_ctx,
    mem_size_ctx,
    get_all_glob_ctx,
    set_all_glob_ctx,
  };

  u3_noun octs = u3at(u3x_sam_4, cor);
  u3_noun p_octs, q_octs;
  u3x_cell(octs, &p_octs, &q_octs);

  c3_w bin_len_w = (c3y == u3a_is_cat(p_octs)) ? p_octs
                                               : u3m_bail(c3__fail);
  c3_y* bin_y = u3r_bytes_alloc(0, bin_len_w, u3x_atom(q_octs));

  M3Result result;

  m3_SetAllocators(u3a_calloc, u3a_free, u3a_realloc);
  m3_SetTransientAllocators(u3a_calloc, u3a_free, u3a_realloc);
  m3_SetMemoryAllocators(u3a_calloc, u3a_free, u3a_realloc);

  IM3Environment wasm3_env = m3_NewEnvironment();
  if (!wasm3_env)
  {
    fprintf(stderr, ERR("env is null"));
    return u3m_bail(c3__fail);
  }
  
  // 2MB stack
  IM3Runtime wasm3_runtime = m3_NewRuntime(
    wasm3_env,
    1 << 21,
    NULL,
    0 /* suspend */
  );
  if (!wasm3_runtime)
  {
    fprintf(stderr, ERR("runtime is null"));
    return u3m_bail(c3__fail);
  }

  void* stk_u = wasm3_runtime->stack;

  IM3Module wasm3_module;
  result = m3_ParseModule(wasm3_env, &wasm3_module, bin_y, bin_len_w);
  if (result)
  {
    fprintf(stderr, ERR("parse binary error: %s"), result);
    return u3m_bail(c3__fail);
  }

  result = m3_LoadModule(wasm3_runtime, wasm3_module);
  if (result)
  {
    fprintf(stderr, ERR("load module error: %s"), result);
    return u3m_bail(c3__fail);
  }

  result = m3_ValidateModule(wasm3_module);
  if (result)
  {
    fprintf(stderr, ERR("validation error: %s"), result); 
    return u3m_bail(c3__fail);
  }

  c3_h n_imports = wasm3_module->numFuncImports;
  u3_noun monad = u3at(u3x_sam_7, cor);
  u3_noun import = u3at(u3x_sam_5, cor);

  u3_noun acc, map;
  u3x_cell(import, &acc, &map);

  lia_state sat = {
    wasm3_module,
    u3_nul,
    u3k(acc),
    map,
    &match,
    u3_none,
    u3_none,
    u3_none
  };

  sat.is_stateful = 0;

  for (c3_h i = 0; i < n_imports; i++)
  {
    M3Function f = wasm3_module->functions[i];
    const char * mod  = f.import.moduleUtf8;
    const char * name = f.import.fieldUtf8;

    result = m3_LinkRawFunctionEx(
      wasm3_module, mod, name,
      NULL, &_link_wasm_with_arrow_map,
      (void *)&sat
    );

    if (result)
    {
      fprintf(stderr, ERR("link error: %s"), result);
      return u3m_bail(c3__fail);
    }
  }

  u3_noun yil;

  result = m3_RunStart(wasm3_module);

  if (result == m3Err_ComputationBlock)
  {
    yil = sat.arrow_yil;
    sat.arrow_yil = u3_none;
    if (yil == u3_none)
    {
      return u3m_bail(c3__fail);
    }
  }
  else if (_deterministic_trap(result))
  {
    fprintf(stderr, WUT("start function call trapped: %s"), result);
    yil = u3nc(2, 0);
  }
  else if (result == m3Err_functionImportMissing)
  {
    return u3m_bail(c3__exit);
  }
  else if (result)
  {
    fprintf(stderr, ERR("start function failed: %s"), result);
    return u3m_bail(c3__fail);
  }
  else
  {
    yil = _reduce_monad(u3k(monad), &sat);
  }

  wasm3_runtime->stack = stk_u;
  m3_FreeRuntime(wasm3_runtime);
  m3_FreeEnvironment(wasm3_env);

  u3a_free(bin_y);

  u3z(match.call_bat);
  u3z(match.memread_bat);
  u3z(match.memwrite_bat);
  u3z(match.call_ext_bat);
  u3z(match.try_bat);
  u3z(match.catch_bat);
  u3z(match.return_bat);
  u3z(match.fail_bat);
  u3z(match.global_set_bat);
  u3z(match.global_get_bat);
  u3z(match.mem_grow_bat);
  u3z(match.mem_size_bat);
  u3z(match.get_acc_bat);
  u3z(match.set_acc_bat);
  u3z(match.get_all_glob_bat);
  u3z(match.set_all_glob_bat);

  u3z(match.call_ctx);
  u3z(match.memread_ctx);
  u3z(match.memwrite_ctx);
  u3z(match.global_set_ctx);
  u3z(match.global_get_ctx);
  u3z(match.mem_grow_ctx);
  u3z(match.mem_size_ctx);
  u3z(match.get_all_glob_ctx);
  u3z(match.set_all_glob_ctx);
  
  #ifdef URWASM_SUBROAD
  //  exit subroad, copying the result
  u3_noun pro = u3m_love(u3nc(yil, sat.acc));
  #else
  u3_noun pro = u3nc(yil, sat.acc);
  #endif

  return pro;
}
