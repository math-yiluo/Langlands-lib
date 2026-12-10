# Compact averages as observations on spaces of uniform moderate growth

Let `π : E → G(𝔸)` be a finite central covering, `σ` a rational lift, `ρ` a
closed matrix embedding of positive size `N`, `R` a real exponent and `L` a
subgroup of `E`. The space `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L`
of `Langlands.Covering.CentralCoverAutomorphicForms` consists of the left
`σ(G(F))`-invariant, right `L`-invariant functions on `E` of uniform moderate
growth with exponent `R` for the adelic norm `‖π e‖_ρ`, with the topology of
the weighted seminorms of their derivatives. Its elements are written through
`UniformGrowthFrechetSpace.toFun`.

Let `B` be a compact subgroup of `E` with a Borel measure `ν` and `a` a
continuous function on `B`. The right compact average of a function `φ` on
`E` is `coverRightCompactKernelAverage B ν a φ` of
`Langlands.Covering.CentralCoverCompactKernelAverage`,

\[
(A_a\varphi)(x)=\int_B a(k)\,\varphi(xk)\,d\nu(k).
\]

The module shows that the averages at single points are continuous linear
forms on the space of uniform moderate growth, and that the averages against
isotypic weights separate points. Together they form a separating family of
observations in the sense of
`Langlands.Analysis.WeakHolomorphicRemovableSingularity`.

## Results

- `exists_compactAverageCLM`: for a finite measure `ν`, a continuous weight
  `a` and a point `x`, there is a continuous linear form `ℓ` on the space of
  uniform moderate growth with `ℓ f = (A_a f)(x)`. Linearity is linearity of
  the integral; the integrand `k ↦ a(k) f(x k)` is continuous on the compact
  group `B`, hence integrable. For continuity, every value is bounded by the
  growth weight times the sup norm of the weighted function:
  `|f(e)| ≤ ‖π e‖_ρ^R · ‖D f‖`, where `D = weightedOneCLM` of
  `Langlands.Covering.CentralCoverUniformGrowthEvaluation` is the continuous
  linear map to bounded functions that divides by the growth weight
  (`toFun_apply_eq_weight_mul`). The weight `growthWeight rho π R` is positive
  and continuous: the source norm is the continuous adelic height divided by
  the positive constant `N^{Σ_v m_v}` (`adelicHeight_eq_scalar_mul_sourceNorm`).
  Integrating gives `|A_a f (x)| ≤ C ‖D f‖` with
  `C = ∫_B |a(k)| ‖π(x k)‖_ρ^R dν(k)`, so the linear form is continuous at `0`
  and hence continuous.
- `eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero`: let `ν` be a
  left-invariant probability measure on `B`, positive on nonempty open sets. An
  element `f` of the space of uniform moderate growth whose averages against
  the isotypic weights `isotypicWeight τ` (`n · conj(tr τ(k))`, of
  `Langlands.Representation.Archimedean.CompactIsotypicProjection`) vanish at
  every point, for every continuous irreducible unitary matrix representation
  `τ` of `B`, is zero. Since `toFun` is injective it suffices that
  `f(x) = 0` for every `x`. The function `k ↦ f(x k)` on `B` is continuous, and
  its integrals against the isotypic weights at every translate `y ∈ B`,
  `∫_B n · conj(tr τ(k)) f(x y k) dν(k)`, are averages of `f` at `x y`, hence
  zero. The completeness of the isotypic projections on a compact group,
  `Langlands.Analysis.eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero` of
  `Langlands.Representation.Unitary.CompactIsotypicCompleteness`, makes the
  function `k ↦ f(x k)` vanish; at `k = 1` this is `f(x) = 0`.
- `eq_zero_of_continuous_of_forall_compactAverage_isotypicWeight_eq_zero`: the
  same separation for any continuous function `u` on `E`, by the same
  argument.
