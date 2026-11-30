# Points over the integers of a finite unramified level

`Langlands/GroupScheme/LocalUnramifiedLevelPoints.lean`, namespace
`Langlands.GroupScheme.LocalUnramified`.

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F`, `Γ = Gal(K/F)`, and `U` an
open normal subgroup of `Γ` with level `E = K^U` and ring of integers `B` (module
`Langlands.GroupScheme.LocalUnramifiedOpenLevel`). Let `M : IntegralModel 𝒪[F] F G` be an
integral model of a group scheme `G` over `F`, and `M.baseChangeUnramified` its base change to
the integers `O_K` of `K`. This module identifies the `U`-fixed integral points of
`M.baseChangeUnramified` in `G(K)` with the `B`-points of `M`, compatibly with the Galois
actions. It also describes the congruence subgroups of `M.baseChangeUnramified` on these points
by congruences modulo powers of the maximal ideal of `B`.

## Coordinates

- `modelCoord F M x a` is the generic coordinate of a point `x ∈ G(K)` (a rational point of
  `baseChanged F K G`) along a regular function `a` of the model, that is,
  `G.affinePointEvaluation` of `baseChangeCoeffEquiv F K G x` at `M.genericCoordinate a`.
- `eq_of_modelCoord_eq`: points with the same coordinates are equal, by injectivity of the
  published `genericModelPointEquiv` and `affineSchemePointEquiv`
  (`genericModelPointEquiv_evaluation`).
- `modelCoord_rationalConjugate`: `σ ∈ Γ` acts on coordinates by `σ`
  (`baseChangeCoeffEquiv_rationalConjugate`).
- `mem_baseChangeUnramified_integralPoints_iff'`: `x` is an integral point of the unramified
  base change exactly when its coordinates are integral over `𝒪[F]` (the published
  `mem_baseChangeUnramified_integralPoints_iff`).

## Level points

`levelPoint F U M : M(B) →* G(K)` sends a point of `M.group` with values in `B` to `G(K)`. It
applies the inclusion `B → K` (`openLevelEmbedding`), then the inverse of the published
multiplicative comparison `M.modelPointEquiv K`, then the inverse of `baseChangeCoeffEquiv`.

- `modelCoord_levelPoint`: the coordinates of `levelPoint y` are the images in `K` of the
  coordinates of `y`.
- `levelPoint_injective`.
- `levelPoint_action`: `levelPoint` carries the action of `σU ∈ Γ/U` on `B`-points
  (`GaloisRingCover.conjugate` by `openLevelAction`) to `rationalConjugate F K G σ`.
- `mem_range_levelPoint_iff`: `x` is a level point exactly when all its coordinates come from
  `B`. The point is reconstructed from its coordinates by the published `affinePointLift`.
- `mem_range_levelPoint_iff_fixed`: `x` is a level point exactly when it is an integral point
  of `M.baseChangeUnramified` and fixed by every element of `U`. This combines the previous
  items with `mem_range_openLevelEmbedding_iff`.

## Congruence subgroups

- `sectionCoord F M s a` is the coordinate in `O_K` of a section `s` of the unramified base
  change, read through the published `baseChangeSectionsEquiv` as a point of `M.group` with
  values in `O_K`. By `sectionCoord_coe`, its image in `K` is the coordinate `modelCoord` of
  the generic point of `s` (the published `genericModelPointEquiv_coefficientPointMap`).
- `baseChangeUnramified_reductionAt_eq_iff`: two sections have the same reduction modulo
  `𝔪_K ^ n` (the published `reductionAt`) exactly when all their coordinates `sectionCoord`
  are congruent modulo `𝔪_K ^ n`. The published `reductionAt_eq_iff_integralCoordinates`
  gives the criterion in the coordinates of the base change. The pullback adjunction
  `ringPointBaseChangeEquiv` and its naturality in the coefficients move it to the
  coordinates of `M`.
- `levelPoint_mul_inv_mem_congruenceSubgroupAt_iff`: for `y₁, y₂ ∈ M(B)` and `n ≥ 1`,
  `levelPoint y₁ · (levelPoint y₂)⁻¹` lies in the `n`-th congruence subgroup
  `M.baseChangeUnramified.congruenceSubgroupAt n` exactly when `y₁ ≡ y₂` modulo `𝔪_B ^ n`
  (`ResidueCocycle.powReduction`). The level points are generic points of sections, by
  `mem_range_levelPoint_iff_fixed`. Membership of the quotient in the congruence subgroup is
  equality of the reductions of these sections, because the published
  `integralPointMap_injective` makes the section of a point unique. The previous item and
  `mem_maximalIdeal_pow_iff` (congruence modulo `𝔪_K ^ n` of elements of `B` is congruence
  modulo `𝔪_B ^ n`) finish the proof.
