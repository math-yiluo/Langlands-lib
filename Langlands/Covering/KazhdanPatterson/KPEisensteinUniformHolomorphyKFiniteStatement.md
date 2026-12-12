# Uniform holomorphy for sections finite under the archimedean compact subgroup

`KPEisensteinUniformHolomorphyKFiniteStatement` specializes
`KPEisensteinUniformHolomorphyKFiniteProperties` to the number field cover built from the
Weil Hilbert symbol, with its rational splitting and every injective coefficient character.
It is an analytic input for integration over compact sets. Kazhdan and Patterson,
*Metaplectic forms*, §II.1, p. 109 describe continuation with values in slowly increasing
functions. The properties below express the compact bounds needed when applying Theorem
II.1.3 and the residue of p. 113 to Whittaker coefficients (§II.2, pp. 120–121).
This module formulates these bounds and does not prove them.

## Domain

Fix `ω`, its real exponent `l`, root characters `χ i j` and completed L-functions `Λ i j`.
In the notation of `KPEisensteinUniformHolomorphyProperties`, restrict `kpEisensteinSections`
to the set `S` of sections satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.
In addition to smoothness and finite level, each such `f` has finite-dimensional span of
right translates by the preimage of the standard compact subgroup at infinity. Require the
dominant-chamber series identity for every flat family through each `f ∈ S` and scalar
meromorphy with common regular domain `U` for every `f ∈ S` and every group element.

## Uniformity

Write `P_b(ν)` for the product over `i < j` of `Λ i j (b + n(ν_i − ν_j))`, and `D_b` for
the points of `U` where each such factor is evaluated at a point of analyticity. For any
specified domain, `IsLocallyUniformHolomorphicAt` requires a family on a neighbourhood of
the centre, differentiable over `ℂ` in the parameter for each group element, agreeing on
the intersection with the domain. For each compact subset of the cover, a single bound must
hold on its product with that neighbourhood. The neighbourhood is chosen before the compact set.

For each `f ∈ S` the five clauses are as follows.

1. On `U`, the series is continuous in the group variable and invariant on the left by `σ` of the rational group.
2. At every point of `U` the series has the stated uniformity on `U`.
3. At every parameter there is an analytic denominator with nonzero germ whose product with the series has the stated uniformity on `U`.
4. In the closed positive chamber away from the hyperplanes where a twisted root character equals the idele norm, the product by `P₁` has this uniformity on `D₁`.
5. For exceptional `ω` and `IsKPExceptionalResidue D S Λ Eis U θ`, the product by `P₀⁻¹` has this uniformity at zero on `D₀`.
