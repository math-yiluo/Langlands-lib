# Analytic dependence of the regular functions on the parameter

This module supplies the identity theorem used to continue identities among rational
families of intertwining operators (module `Langlands.Representation.NormalizedIntertwining.Basic`)
from an open set of parameters to all parameters. Throughout, `ι` is a finite type and
`t ∈ ℂ^ι` is the parameter.

## Dominant chamber

`convergenceRegion m c` imposes `Re(s_i − s_j) > c` for each `i < j`.
It is open by continuity and finite intersection. It is nonempty because the
real parameters `s_i = −ki` with `k = max(c, 0) + 1` satisfy the inequalities.

## Entire functions

`IsEntire c` says that `c : ℂ^ι → ℂ` is analytic at every point (`AnalyticOnNhd ℂ c univ`).
Constants, coordinates, sums, differences, negatives, products, finite sums and products,
compositions with continuous linear maps `ℂ^κ → ℂ^ι`, and `exp ∘ c` are entire
(`IsEntire.const`, `IsEntire.coord`, `IsEntire.add`, `IsEntire.sub`, `IsEntire.neg`,
`IsEntire.mul`, `IsEntire.finsetSum`, `IsEntire.finsetProd`, `IsEntire.comp_clm`,
`IsEntire.cexp`).

- `IsEntire.eq_zero_of_eqOn_open`: an entire function that vanishes on a nonempty open set
  vanishes everywhere. Proof: it vanishes near a point of the set, and `ℂ^ι` is
  preconnected, so Mathlib's `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`
  applies.
- `IsEntire.dense_ne_zero`: if an entire function is not identically zero, its nonvanishing
  set is dense. Proof: if that set missed a nonempty open set, the function would vanish
  on it, hence everywhere.
- `IsEntire.isOpen_ne_zero`: the nonvanishing set is open, since the function is
  continuous.

## The regular functions are entire

`isEntire_regularEval` applies `analyticOnNhd_regularEval` from `RegularEvalAnalytic`
with the predicate `IsEntire`. Each regular function on the unramified character
parameters therefore gives an entire scalar coefficient for a vector family.

## Entire families of vectors

For a complex vector space `W`, `IsEntireFamily E` says that `E : ℂ^ι → W` has the form
`E t = ∑_{l < n} c_l(t) • w_l` for finitely many entire `c_l` and vectors `w_l`. The
following lemmas are proved directly from the definition:

- such families are closed under constants, sums, differences, negation, multiplication
  by an entire scalar, finite sums, and composition with a linear map `W → W'`
  (`IsEntireFamily.const`, `.add`, `.sub`, `.neg`, `.smul`, `.sum`, `.map`);
- `IsEntireFamily.eq_zero_of_eqOn_open`: if such a family vanishes on a nonempty open set,
  it vanishes everywhere. Proof: a vector is zero when every linear form kills it
  (`Module.forall_dual_apply_eq_zero_iff`). For a linear form `φ`, the function
  `t ↦ φ(E t) = ∑ c_l(t) φ(w_l)` is entire and vanishes on the open set, so it vanishes
  everywhere by `IsEntire.eq_zero_of_eqOn_open`.
