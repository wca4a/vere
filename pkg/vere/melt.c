#include "allocate.h"
#include "canon.h"
#include "events.h"
#include "hashtable.h"
#include "jets.h"
#include "options.h"
#include "retrieve.h"
#include "vortex.h"
#include "vere.h"

typedef struct {
  _canon_atoms vat_u;
  _canon_cells cel_u;
  c3_w    len_w;
  c3_w    siz_w;
  u3_noun *tac;
  c3_w    cor_w;     //  report: cells headed %core on the stack
  c3_d    dup_d[2];  //  report: duplicate cells, under a %core and not
  c3_d    new_d[2];  //  report: cells first seen, likewise
} _melt_ctx;

/* _melt_core(): [som] is headed %core, as a core's type is. a heuristic:
**               the report takes what's under such a cell for type.
*/
static inline c3_t
_melt_core(u3_noun hed)
{
  return c3__core == hed;
}

static u3_noun
_melt_canon_next(_melt_ctx *can_u, u3_noun som)
{
  _canon_atoms_itr vit_u;
  _canon_cells_itr cit_u;

  while ( 1 ) {
    if ( c3y == u3a_is_cat(som) ) return som;

    if ( c3n == u3a_is_cell(som) ) {
      vit_u  = vt_get_or_insert(&can_u->vat_u, som);
      u3_assert( !vt_is_end(vit_u) ); // OOM
      return vit_u.data->key;
    }

    cit_u = vt_get(&can_u->cel_u, som);
    if ( !vt_is_end(cit_u) ) {
      if ( cit_u.data->key != som ) {
        can_u->dup_d[!(can_u->cor_w || _melt_core(u3h(som)))]++;
      }
      return cit_u.data->key;
    }

    if ( can_u->len_w == can_u->siz_w ) {
      can_u->siz_w += c3_min(can_u->siz_w, 1024);
      can_u->tac    = c3_realloc(can_u->tac, sizeof(*can_u->tac) * can_u->siz_w);
    }

    can_u->tac[can_u->len_w++] = u3a_to_off(som) >> u3a_vits;
    can_u->cor_w += _melt_core(u3h(som));
    som = u3h(som);
    continue;
  }
}

static inline void __attribute__((always_inline))
_melt_xchange(u3_noun new, u3_noun *som)
{
  u3_noun old = *som;

  if ( old != new ) {
    *som = u3k(new);
    u3z(old);
  }
}

static u3_noun
_melt_canon(_melt_ctx *can_u, u3_noun can)
{
  _canon_cells_itr cit_u;
  u3a_cell  *cel_u;
  u3_noun     *top;

  can_u->len_w = 0;

  can = _melt_canon_next(can_u, can);

  while ( can_u->len_w ) {
    top = &(can_u->tac[can_u->len_w - 1]);

    if ( !(*top >> (u3a_word_bits - 1)) ) {                       // head frame
      cel_u = u3to(u3a_cell, *top << u3a_vits);
      _melt_xchange(can, &cel_u->hed);
      *top |= ((c3_w)1) << (u3a_word_bits - 1);                          // tail frame
      can   = _melt_canon_next(can_u, cel_u->tel);
    }
    else {
      *top  &= (((c3_w)1) << (u3a_word_bits - 1)) - 1;
      *top <<= u3a_vits;
      cel_u  = u3to(u3a_cell, *top);
      _melt_xchange(can, &cel_u->tel);
      cit_u  = vt_get_or_insert(&can_u->cel_u, u3a_to_pom(*top));
      u3_assert( !vt_is_end(cit_u) ); // OOM
      can    = cit_u.data->key;

      if ( can != u3a_to_pom(*top) ) can_u->dup_d[!can_u->cor_w]++;
      else                           can_u->new_d[!can_u->cor_w]++;
      can_u->cor_w -= _melt_core(cel_u->hed);

      can_u->len_w--;
    }
  }

  return can;
}

static void
_melt_canon_ptr(_melt_ctx *can_u, u3_noun *som)
{
  u3_noun can = _melt_canon(can_u, *som);
  _melt_xchange(can, som);
}

static void
_melt_walk_hamt(u3_noun kev, void* ptr_v)
{
  _melt_ctx *can_u = ptr_v;
  (void)_melt_canon(can_u, kev);
}

static c3_c*        _melt_rep_c;  //  the report
static size_t       _melt_len_i;  //    its length
static size_t       _melt_cap_i;  //    its room
static c3_c* const* _melt_pax_c;  //  label paths picked
static c3_w         _melt_pax_w;  //    how many
static c3_w         _melt_hit_w;  //    roots they matched

/* u3_melt_told(): the last u3_melt_all()'s report (u3_melt_tell).
*/
const c3_c*
u3_melt_told(void)
{
  return _melt_rep_c ? _melt_rep_c : "";
}

/* u3_melt_pick(): limit the next u3_melt_all() to the roots at or
**                 under the [len_w] label paths [pax_c].
*/
void
u3_melt_pick(c3_c* const* pax_c, c3_w len_w)
{
  _melt_pax_c = pax_c;
  _melt_pax_w = len_w;
}

/* _melt_pick(): the root labeled [nam_c] is to be walked: nothing is
**               picked, or it's at or under a picked path.
*/
static c3_t
_melt_pick(const c3_c *nam_c)
{
  c3_w i_w;

  if ( !_melt_pax_w ) {
    return 1;
  }

  for ( i_w = 0; i_w < _melt_pax_w; i_w++ ) {
    size_t len_i = strlen(_melt_pax_c[i_w]);

    if (  (0 == strncmp(nam_c, _melt_pax_c[i_w], len_i))
       && (('/' == nam_c[len_i]) || (0 == nam_c[len_i])) )
    {
      _melt_hit_w++;
      return 1;
    }
  }
  return 0;
}

/* _melt_line(): under u3_melt_tell, record that the step [nam_c] freed
**               [byt_ds] bytes, with the cells met since the last line.
*/
static void
_melt_line(FILE *fil_u, c3_w opt_w, const c3_c *nam_c,
           _melt_ctx *can_u, c3_ds byt_ds)
{
  if ( opt_w & u3_melt_tell ) {
    c3_c lin_c[1024];
    c3_i len_i = snprintf(lin_c, sizeof(lin_c),
                   "melt-report: step=%s bytes=%" PRId64
                   " dup_type=%" PRIu64 " dup_else=%" PRIu64
                   " new_type=%" PRIu64 " new_else=%" PRIu64
                   " atoms=%zu cells=%zu\n",
                   nam_c, byt_ds,
                   can_u->dup_d[0], can_u->dup_d[1],
                   can_u->new_d[0], can_u->new_d[1],
                   vt_size(&can_u->vat_u), vt_size(&can_u->cel_u));

    if ( (len_i > 0) && ((size_t)len_i < sizeof(lin_c)) ) {
      if ( (_melt_len_i + (size_t)len_i + 1) > _melt_cap_i ) {
        _melt_cap_i = c3_max(2 * _melt_cap_i, (size_t)1 << 16);
        _melt_rep_c = c3_realloc(_melt_rep_c, _melt_cap_i);
      }
      memcpy(_melt_rep_c + _melt_len_i, lin_c, (size_t)len_i + 1);
      _melt_len_i += (size_t)len_i;

      if ( fil_u ) {
        fprintf(fil_u, "%.*s\r\n", len_i - 1, lin_c);
      }
    }
  }

  memset(can_u->dup_d, 0, sizeof(can_u->dup_d));
  memset(can_u->new_d, 0, sizeof(can_u->new_d));
}

/* _melt_report(): under u3_melt_tell, record what the step [nam_c]
**                 freed, and the cells it met, since the last call.
*/
static void
_melt_report(FILE *fil_u, c3_w opt_w, const c3_c *nam_c,
             _melt_ctx *can_u, c3_w *las_w)
{
  c3_w now_w = u3a_idle(u3R);

  _melt_line(fil_u, opt_w, nam_c, can_u,
             ((c3_ds)now_w - (c3_ds)*las_w) * (c3_ds)sizeof(c3_w));
  *las_w = now_w;
}

/* _melt_ream(): what the startup rebuild of the home-road hashcons set
**               freed from each of the runtime's roots, if it measured
**               (u3m_Ream_tel_t): the rebuild canonicalizes them before
**               melt runs, so melt's own steps find them clean.
*/
static void
_melt_ream(FILE *fil_u, c3_w opt_w, _melt_ctx *can_u)
{
  static const c3_c* nam_c[u3m_ream_roots] = {
    "rebuild/memo", "rebuild/ford", "rebuild/bytecode",
    "rebuild/warm", "rebuild/bash", "rebuild/hot", "rebuild/cold"
  };
  c3_w i_w;

  if ( !u3m_Ream_tel_t ) return;

  for ( i_w = 0; i_w < u3m_ream_roots; i_w++ ) {
    _melt_line(fil_u, opt_w, nam_c[i_w], can_u, u3m_Ream_fre_ds[i_w]);
  }
}

/* _melt_whey(): arvo's |mass report, as u3_mars_grab() asks for it:
**               a list of [label %.y noun] and [label %.n list].
**               null if arvo gives none.
*/
static u3_noun
_melt_whey(void)
{
  u3_noun sac = u3_nul;
  u3_noun sam, gon;

  {
    u3_noun pax = u3nc(c3__whey, u3_nul);
    u3_noun lyc = u3nc(u3_nul, u3_nul);
    sam = u3nt(lyc, c3n, u3nq(c3__once, u3_blip, u3_blip, pax));
  }

  gon = u3m_soft(0, u3v_peek, sam);

  {
    u3_noun tag, dat, val;

    if (  (c3y == u3r_cell(gon, &tag, &dat))
       && (u3_blip == tag)
       && (c3y == u3du(dat))
       && (c3y == u3r_pq(u3t(dat), c3__omen, 0, &val))
       && (c3y == u3r_p(val, c3__mass, &sac)) )
    {
      u3k(sac);
    }
    else {
      sac = u3_nul;
    }
  }

  u3z(gon);
  return sac;
}

/* _melt_mass(): canonicalize the leaves of the |mass node [mas] in turn,
**               each under its label path, below [pre_c]. a leaf's noun
**               is canonicalized in place; its root cell stays, as the
**               state holds it.
*/
static void
_melt_mass(FILE *fil_u, c3_w opt_w, _melt_ctx *can_u, c3_w *las_w,
           u3_noun mas, const c3_c *pre_c)
{
  u3_noun lab, tal, yes, dat;
  c3_c    nam_c[512];

  if (  (c3n == u3r_cell(mas, &lab, &tal))
     || (c3y == u3du(lab))
     || (c3n == u3r_cell(tal, &yes, &dat)) )
  {
    return;
  }

  {
    c3_c* lab_c = u3r_string(lab);
    c3_c* c;

    for ( c = lab_c; *c; c++ ) {
      if ( (*c <= ' ') || ('=' == *c) || ('/' == *c) || (*c > '~') ) *c = '_';
    }
    snprintf(nam_c, sizeof(nam_c), "%s/%s", pre_c, lab_c);
    c3_free(lab_c);
  }

  if ( c3y == yes ) {
    if ( _melt_pick(nam_c) ) {
      (void)_melt_canon(can_u, dat);
      _melt_report(fil_u, opt_w, nam_c, can_u, las_w);
    }
  }
  else if ( c3n == yes ) {
    while ( c3y == u3du(dat) ) {
      _melt_mass(fil_u, opt_w, can_u, las_w, u3h(dat), nam_c);
      dat = u3t(dat);
    }
  }
}

c3_w
u3_melt_all(FILE *fil_u, c3_w opt_w)
{
  c3_w     pre_w = u3a_idle(u3R);
  c3_w     las_w;
  u3_noun    sac = u3_nul;
  _melt_ctx can_u = {0};

  // Verify that we're on the main road.
  //
  u3_assert( &(u3H->rod_u) == u3R );

  if ( opt_w & u3_melt_memo ) {
    u3h_free(u3R->cax.per_p);
    u3R->cax.per_p = u3h_new_cache(u3C.per_w);
  }

  if ( opt_w & u3_melt_ford ) {
    u3h_free(u3R->cax.for_p);
    u3R->cax.for_p = u3h_new_cache(u3C.per_w);
  }

  if ( (opt_w & u3_melt_memo) && (opt_w & u3_melt_ford) ) {
    u3h_free(u3R->dup_p);
    u3R->dup_p = u3h_new();
  }

  u3z(u3H->rod_u.bug.mer);

  can_u.siz_w = 32;
  can_u.tac   = c3_malloc(sizeof(*can_u.tac) * can_u.siz_w);

  vt_init(&can_u.vat_u);
  vt_init(&can_u.cel_u);

  _melt_len_i = 0;
  _melt_hit_w = 0;
  if ( _melt_rep_c ) _melt_rep_c[0] = 0;

  if ( !(opt_w & u3_melt_mass) ) {
    _melt_pax_w = 0;
  }
  else {
    //  ask before the reclaim, which then frees what the asking cached
    //
    sac = _melt_whey();

    if ( (u3_nul == sac) && fil_u ) {
      fprintf(fil_u, "melt: no |mass report from arvo\r\n");
    }
  }

  _melt_ream(fil_u, opt_w, &can_u);

  las_w = u3a_idle(u3R);
  u3m_reclaim();
  _melt_report(fil_u, opt_w, "reclaim", &can_u, &las_w);

  //  the arvo state: label by label, then whatever no label reached
  //
  {
    u3_noun lis = sac;

    while ( c3y == u3du(lis) ) {
      _melt_mass(fil_u, opt_w, &can_u, &las_w, u3h(lis), "arvo");
      lis = u3t(lis);
    }
    u3z(sac);
  }

  if ( _melt_pick("arvo") ) {
    _melt_canon_ptr(&can_u, &(u3A->roc));
    _melt_report(fil_u, opt_w, "arvo", &can_u, &las_w);
  }
  if ( _melt_pick("runtime/cold") ) {
    u3h_walk_with(u3R->jed.cod_p, _melt_walk_hamt, &can_u);
    _melt_report(fil_u, opt_w, "runtime/cold", &can_u, &las_w);
  }
  if ( _melt_pick("runtime/memo") ) {
    u3h_walk_with(u3R->cax.per_p, _melt_walk_hamt, &can_u);
    _melt_report(fil_u, opt_w, "runtime/memo", &can_u, &las_w);
  }
  if ( _melt_pick("runtime/ford") ) {
    u3h_walk_with(u3R->cax.for_p, _melt_walk_hamt, &can_u);
    _melt_report(fil_u, opt_w, "runtime/ford", &can_u, &las_w);
  }

  if ( _melt_pax_w && !_melt_hit_w && fil_u ) {
    fprintf(fil_u, "melt: no root at or under the paths given\r\n");
  }
  _melt_pax_w = 0;

  //  drop registrations of unreachable batteries, once everything is
  //  canonical. the home-road hashcons set holds references to them,
  //  and this melt has canonicalized anyway.
  //
  if ( opt_w & u3_melt_cold ) {
    c3_w tot_w, dea_w;
    c3_w num_w = u3j_prune(&tot_w, &dea_w);

    u3h_free(u3R->dup_p);
    u3R->dup_p = u3h_new();

    if ( fil_u ) {
      fprintf(fil_u, "melt: dropped %" PRIc3_w " of %" PRIc3_w
                     " batteries (%" PRIc3_w " unreachable, %" PRIc3_w
                     " kept as parents)\r\n",
                     num_w, tot_w, dea_w, dea_w - num_w);
    }
  }

  u3j_boot(c3n);
  u3j_ream();

  if ( fil_u ) {
    fprintf(fil_u, "atoms (%zu)", vt_size(&can_u.vat_u));
    u3a_print_memory(fil_u, "", (c3_w)vt_bucket_count(&can_u.vat_u));
    fprintf(fil_u, "cells (%zu)", vt_size(&can_u.cel_u));
    u3a_print_memory(fil_u, "", (c3_w)vt_bucket_count(&can_u.cel_u));
  }

  vt_cleanup(&can_u.vat_u);
  vt_cleanup(&can_u.cel_u);

  c3_free(can_u.tac);

  u3H->rod_u.bug.mer = u3i_tape("emergency buffer");

  return u3a_idle(u3R) - pre_w;
}

c3_w
u3_meld_all(FILE *fil_u, c3_w opt_w)
{
  c3_w pre_w = u3a_open(u3R);
  c3_y pha_y = u3e_Phase;

  u3e_Phase = u3e_pha_pack;

  (void)u3_melt_all(fil_u, opt_w);
  (void)u3m_pack();

  u3e_Phase = pha_y;
  return u3a_open(u3R) - pre_w;
}
