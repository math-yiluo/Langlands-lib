# The torsor trace and geometric cohomological pullback

`Langlands/Geometry/EtaleTorsorInverseImageTrace.lean`, namespace
`Langlands.Geometry.EtaleTorsorTrace`.

The cohomology trace `cohomologyTrace P R hP q` of `Langlands.Geometry.EtaleTorsorCohomologyTrace`
is stated with the étale restriction functor `restriction π` along the structure map
`π = proj P` of a finite geometric étale torsor `P` over `X` with finite group `Γ`. The cohomology
of the level schemes in the Library is functorial through the inverse image functors
`EtaleInverseImage.inverseImage` and the geometric cohomological pullback
`EtaleDerivedGlobalPullback.cohomologyPullback` (with its coefficient variant
`cohomologyPullbackWithCoefficients`). This module transports the trace and its two identities to
that setting, through the identification `inverseImageIsoRestriction π R` of the inverse image
along an étale map with restriction.

## Declarations

- `inverseImageTrace P R hP q : inverseImage π R ⋙ cohomology P.V.left R q ⟶ cohomology X R q`,
  the map of `inverseImageIsoRestriction` on cohomology followed by `cohomologyTrace`;
  `inverseImageTrace_app` unfolds its component.
- `deckInverseImage P R γ F : σ_γ^* π^* F ⟶ π^* F`, the coefficient identification for the deck
  automorphism `σ_γ = deck P γ`, built from `inverseImageComp` and `inverseImageCongr` (with
  `deck_comp P γ : σ_γ ≫ π = π`).
- `cohomologyPullback_inverseImageTrace`: for every sheaf `F` of `R`-modules on `X`,
  `(cohomologyPullback π R q).app F ≫ (inverseImageTrace P R hP q).app F = Fintype.card Γ • 𝟙 _`.
- `inverseImageTrace_cohomologyPullback`:
  `(inverseImageTrace P R hP q).app F ≫ (cohomologyPullback π R q).app F =
  ∑ γ : Γ, cohomologyPullbackWithCoefficients σ_γ R q (deckInverseImage P R γ F)`.

The two identities assume derived categories for sheaves of `R`-modules on `X` and on the total
scheme and for `R`-modules (`HasDerivedCategory` instances), as the geometric pullback does.

## Proofs

Both identities rewrite `cohomologyPullback π` as `cohomologyMap π` followed by the map of
`inverseImageIsoRestriction` on cohomology (`cohomologyPullback_restriction` from
`Langlands.Geometry.EtaleInverseImageRestrictionCoherence`). The first then reduces to
`cohomologyMap_cohomologyTrace`. For the second, `cohomologyTrace_cohomologyMap` gives a sum over
`γ`; the summand for `γ` is the derived map of `σ_γ` with coefficient map `deckCoeff P R γ`,
conjugated by `inverseImageIsoRestriction`. The naturality of `cohomologyMap σ_γ` and
`cohomologyPullback_restriction` for `σ_γ` turn it into `cohomologyPullbackWithCoefficients σ_γ`
with coefficient map the composite of the restriction identifications and `deckCoeff`; this
composite equals `deckInverseImage P R γ F` by the coherence lemmas
`inverseImageIsoRestriction_comp` and `inverseImageIsoRestriction_congr`, which compare
`inverseImageComp` and `inverseImageCongr` with `restrictionComp` and `restrictionCongr`.
