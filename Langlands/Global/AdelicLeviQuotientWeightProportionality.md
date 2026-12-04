# Weighted integrals over `Γ \ M(𝔸)` are proportional to the integral of the weight

Module `Langlands.Global.AdelicLeviQuotientWeightProportionality`, namespace
`Langlands.Global.InducedInnerProductIntegrable`.

## Purpose

Let `M` be an affine group of finite type over a number field `F` with a central split torus `A`
such that restriction of characters `X^*(M) → X^*(A)` is injective with image of finite index, so
that `M(𝔸) = A_M × M(𝔸)¹` with `A_M` the positive points of `A`
(`PositiveRealTorus.normOneDecomposition`). Lapid (*On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, 2011, §5.2, p.320) defines the integral `I^G` as a sum over the
standard parabolic subgroups `P` of integrals over the quotients `P(F) \ G(𝔸)¹` of the norm-one
group; the Levi integral `I^{M_Q}` is
its analogue for `M_Q`, and §7 (p.324) uses its average `∫_K I^{M_Q}(·, ·, T, ω) dk` over `K`.
The Library's `leviTwistedTruncatedInnerProduct` is the weighted full-Levi version of this
integral: it integrates over quotients of `M_Q(𝔸)` instead of `M_Q(𝔸)¹`, against an arbitrary
weight `β` in coordinates of `𝔞_Q`. The factorization of `I_Q` through the Levi integral
(`RegularizedTruncatedInnerProductFactorizationStatement`) assumes `∫ β = 1`. Comparing a term of
`I_Q`, written as an integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)` against a central weight, with this
weighted integral rests on the fact proved here: for a function that is invariant under `A_M`,
the integral against a weight `θ` in the direction of `A_M` is `∫ θ` times a constant
independent of `θ`. The statements are internal.

## Products of a function and a weight

* `integrable_of_integrable_mul_prod`: if `(z, b) ↦ β(b) g(z)` is integrable on `Z × B` for
  s-finite measures and `∫ β ≠ 0`, then `g` is integrable on `Z`. Indeed `β(b) g` is integrable
  for almost every `b`; if `g` were not integrable, `β` would vanish almost everywhere.
* `integrable_and_integral_mul_prod_of_ratio`: under the same hypotheses, for every integrable
  `Θ` on `B` the function `Θ(b) g(z)` is integrable on `Z × B` and
  `∫ Θ(b) g(z) = (∫ Θ / ∫ β) ∫ β(b) g(z)`; both integrals are products (`integral_prod_mul`).

## The quotient of `M(𝔸)` by a discrete subgroup of `M(𝔸)¹`

* `discreteQuotientMeasure_eq_map_normOne_positive_of_map_eq`. Let `Γ'` be a discrete subgroup of
  `M(𝔸)¹`, `Γ` its image in `M(𝔸)`, and `μ_M` a Haar measure of `M(𝔸)`, equal to `c` times the
  Haar measure `Measure.haar`. The quotient measure of `μ_M` on `Γ \ M(𝔸)`
  (`LeftCosetSpace.discreteQuotientMeasure`) is the image under `(n, b) ↦ Γ n b` of the product of
  `c` times the Haar measure of `M(𝔸)¹`, restricted to the chosen fundamental domain of `Γ'`, and
  the measure `normalizedPositiveHaarMeasure` of `A_M`.
  Proof: `Measure.haar` on `M(𝔸)` is the image of the product measure on `A_M × M(𝔸)¹`
  (`map_normalizedPositiveHaarMeasure_prod`, module `Langlands.Global.AdelicSplitCenterHaar`);
  the factors are exchanged because `A_M` is central; then
  `LeftCosetSpace.discreteQuotientMeasure_map_mul_prod` (module
  `Langlands.Global.LeftCosetCompactFactorUnfolding`) applies to the subgroup `M(𝔸)¹`.
* `discreteQuotientMeasure_eq_map_normOne_positive`: the same for a discrete subgroup `Γ` of
  `M(𝔸)` contained in `M(𝔸)¹`, with `Γ'` the subgroup `Γ` regarded in `M(𝔸)¹`.
* `integrable_iff_and_integral_weight_eq`. Let `κ` be a finite measure on `X`, `f` a map from
  `A_M` to `ℝⁿ`, and `Y : M(𝔸) → ℝⁿ` a measurable function, left invariant under `Γ`, with
  `Y(n b) = f(b)` for `n ∈ M(𝔸)¹`, `b ∈ A_M`. Let `G₀(x, m)` be jointly measurable, left invariant
  under `Γ` in `m`, with `G₀(x, n b) = G₀(x, n)`. For a measurable weight `θ` on `ℝⁿ`, the
  function `θ(Y(m)) G₀(x, m)` is integrable on `X × Γ \ M(𝔸)` if and only if `θ(f(b)) G₀(x, n)` is
  integrable on `(X × M(𝔸)¹) × A_M` for the product of `κ`, the measure on the fundamental domain
  of the previous theorems and the measure of `A_M`; the two integrals are equal.
  Proof: the previous theorem, the invariance of the integrand (which removes the chosen
  representatives of the classes), and the associativity of products of measures.
* `integrable_and_integral_weight_mul`. Suppose in addition that `f` is a homeomorphism of `A_M`
  onto `ℝⁿ` with `f(b b') = f(b) + f(b')`. If `β(Y(m)) G₀(x, m)` is integrable on
  `X × Γ \ M(𝔸)` for a measurable weight `β` with `∫ β = 1`, then for every measurable integrable
  weight `Θ` the function `Θ(Y(m)) G₀(x, m)` is integrable on `X × Γ \ M(𝔸)` and

  `∫ Θ(Y(m)) G₀(x, m) = (∫ Θ) · ∫ β(Y(m)) G₀(x, m)`.

  Proof: by the previous theorem both integrals are integrals of products `θ(f(b)) · G₀(x, n)`.
  The image of the Haar measure of `A_M` under `f` is an additive Haar measure on `ℝⁿ`
  (`InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul`, module
  `Langlands.Global.AdelicInducedInnerProductGramCoordinateProof`), hence `c_A` times Lebesgue
  measure with `c_A > 0`; so `∫ θ(f(b)) db = c_A ∫ θ`. Then
  `integrable_and_integral_mul_prod_of_ratio` applies, and the constant `c_A` cancels.

In the application `X = K` with its Haar probability measure, `Γ = (R ∩ M_Q)(F)`, `f` is the
coordinate homeomorphism `InducedInnerProductGram.torusCoordinateHomeomorph` of the canonical
split component, `Y(m)` are the coordinates of `H_Q(m)`, and `G₀` is the part of the integrand of
the Levi integral that is invariant under the split component.
