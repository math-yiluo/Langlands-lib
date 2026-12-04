# Comparison of the fibre exponentials with complex exponentials

The module `Langlands.AbelianScheme.ComplexFamilyComparison` compares an arbitrary complex
exponential `e : ComplexExponential (complexAbelianFiber A q)` of a fibre (the structure of
`Langlands.AbelianScheme.ComplexExponentialStatement`) with the fibre exponential
`W.exp q : K → A_q(ℂ)` of the module `Langlands.AbelianScheme.ComplexFamilyExponential`, for a
window `W` of chart data `D : ChartData A p` and a point `q ∈ W.qball`. The result is a
`ℂ`-linear isomorphism `W.cmpEquiv hq e : ℂ^{dim e} ≃ K` with `W.exp q ∘ cmpEquiv = e.exp`.
In particular it identifies the period lattice of `e` (the kernel of `e.exp`) with the kernel
of `W.exp q`. This is the uniqueness of the exponential of a commutative complex Lie group: a
continuous homomorphism from `ℂ^d` that is a local diffeomorphism at `0` is determined by its
differential. Only the fields `exp`, `quotient`, `discrete` and `analyticAt` of `e` are used.

`exists_ball_discrete`: a discrete `ℤ`-submodule of a normed group meets some ball around `0`
only in `0`.

## The complex exponential in the total space

- `expPoint e w` is the point `complexAbelianFiberPoint A q (e.exp w)` of the total space;
  `expPoint_proj`, `expPoint_zero` (`0` maps to the zero section over `q`), and
  `continuous_expPoint` (`e.exp` is continuous for the fibre's point topology since it is a
  quotient map, and `continuous_fiberPoint`).
- `regularC2At_exp`: `w ↦ e.exp w` is a regular `C²` family of points of the fibre in the
  sense of `PointManifold.Analytic.RegularC2Families`: the local values of regular functions
  along it are analytic by the field `analyticAt` of `e`, rewritten with the Library's
  `complexLocalValue_eq`. Hence `regularC2At_expPoint`, by composition with the morphism
  `fiberIncl A q`.

## The logarithm of the complex exponential

`W.logExp e w = W.lg (expPoint e w)` reads the complex exponential through the local logarithm
of the total space.

- `eventually_mem_tball`, `logExp_zero`, `continuousAt_logExp`: near `w = 0`, `expPoint e w`
  stays in `W.tball`, and `W.logExp e` is continuous at `0` with value `0`.
- `exp_logExp`: on `W.tball`, `W.exp q (W.logExp e w) = e.exp w`, with `‖W.logExp e w‖ ≤ r/16`.
- `GoodRadius e ρ`: `ρ > 0` and for `‖w‖ < ρ` both `‖W.logExp e w‖ ≤ r/32` and
  `W.exp q (W.logExp e w) = e.exp w`; `exists_goodRadius` gives one by continuity.
- `logExp_add`, `logExp_nsmul`: on a good ball, `W.logExp e` is additive and commutes with
  multiplication by natural numbers, since `W.exp q` is a homomorphism that is injective on the
  ball of radius `r/16` (`exp_injOn`).

## The comparison map

- `differentiableAt_logExp`: `W.logExp e` is complex differentiable at `0`. Near `0` it is the
  composite of the `C²` map `w ↦ (crd (expPoint e w)).2` (by `regularC2At_expPoint`,
  `RegularC2At.contDiffAt_toCoord` and the regularity of the adapted chart, field
  `contDiffAt_chart` of the window) with `localLog D.law r (toCoord q)`, which is
  differentiable at `0` (`UniformLaw.differentiableAt_localLog_zero`).
- `cmp e` is the derivative of `W.logExp e` at `0`, a continuous `ℂ`-linear map
  `ℂ^{dim e} → K`.
- `logExp_eq_cmp`: on a good ball, `W.logExp e = cmp e`. For `w` in the ball and `N` large,
  `logExp(w) - cmp(w) = N (logExp(w/N) - cmp(w/N))` by `logExp_nsmul`, and the
  differentiability estimate at `0` makes the right side smaller than any `ε`.
- `exp_cmp`: `W.exp q (cmp e w) = e.exp w` for all `w`, by writing `w = N (w/N)` with `w/N`
  in a good ball and using that both sides are homomorphisms.
- `cmp_injective`: if `cmp e w = 0` with `w ≠ 0`, every real multiple of `w` lies in the period
  lattice of `e` by `exp_cmp`, contradicting its discreteness (`exists_ball_discrete`).
- `countable_ker`: the kernel of `W.exp q` is countable, since balls of radius `r/32` around
  its elements are pairwise disjoint open sets (`exp_eq_zero_of_small`).
- `cmp_surjective`: otherwise a nonzero linear functional `ℓ` on `K` vanishes on the range of
  `cmp e`. For every `c ∈ ℂ` choose `k` with `ℓ k = c`; by surjectivity of `e.exp` some `w` has
  `e.exp w = W.exp q k`, and then `k - cmp e w` lies in the kernel of `W.exp q` with
  `ℓ`-value `c`. So `ℓ` maps the countable kernel onto `ℂ`, which is uncountable
  (`not_countable_complex`).
- `cmpEquiv hq e` is `cmp e` as a linear equivalence; `exp_cmpEquiv` and
  `mem_periodLattice_iff` (`w ∈ e.periodLattice` if and only if
  `W.exp q (cmpEquiv hq e w) = 0`).
