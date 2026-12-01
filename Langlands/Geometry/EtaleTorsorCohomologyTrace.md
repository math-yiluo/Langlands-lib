# The trace on étale cohomology along a finite geometric étale torsor

`Langlands/Geometry/EtaleTorsorCohomologyTrace.lean`, namespace
`Langlands.Geometry.EtaleTorsorTrace`.

Let `P` be a finite geometric étale torsor over `X` with finite group `Γ`, structure map
`π = proj P` and deck automorphisms `σ_γ = deck P γ` (see
`Langlands.Geometry.EtaleTorsorSectionTrace`). This module derives the trace of global sections
`sectionTrace P R hP` of that module to a trace on étale cohomology in every degree `q`,

`cohomologyTrace P R hP q : H^q(P.V.left, π^* F) ⟶ H^q(X, F)`,

natural in the sheaf `F` of `R`-modules, and proves the two standard identities of a trace along
a finite Galois covering: pulling back along `π` and then tracing is multiplication by `|Γ|`, and
tracing and then pulling back is the sum over `γ ∈ Γ` of the maps of the deck automorphisms on
cohomology. Here the pullback is `EtalePullback.cohomologyMap π R q` and the deck maps are
`cohomologyMapWithCoefficients σ_γ R q` with the coefficient identification `deckCoeff P R γ`
(from `Langlands.Geometry.EtaleDerivedPullbackFunctoriality`).

## Declarations

General right derived functors (first section, for additive functors `F G : C ⥤ D` between
abelian categories, `C` with injective resolutions):

- `mapHomologicalComplex_sum_app`, `mapHomologicalComplex_nsmul_app`: the map of a finite sum,
  respectively of a natural-number multiple, of natural transformations on cochain complexes is
  the sum, respectively the multiple, of the maps.
- `rightDerived_sum`: `NatTrans.rightDerived (∑ i ∈ s, α i) n = ∑ i ∈ s, NatTrans.rightDerived (α i) n`.
- `rightDerived_nsmul`: `NatTrans.rightDerived (k • α) n = k • NatTrans.rightDerived α n`.

The torsor trace:

- `cohomologyTrace P R hP q`: the inverse of the identification
  `restrictionDerivedIso π R q` of `H^q(P.V.left, π^* -)` with the `q`-th right derived functor of
  `restriction π ⋙ sections P.V.left R`, followed by the right derived transformation of
  `sectionTrace P R hP`.
- `cohomologyTrace_app_ofResolution`: its component at `F` computed on any injective resolution
  `I` of `F`, through the restricted resolution `restrictedResolution π R I`.
- `cohomologyMap_cohomologyTrace`:
  `cohomologyMap π R q ≫ cohomologyTrace P R hP q = Fintype.card Γ • 𝟙 _`.
- `cohomologyTrace_cohomologyMap`: for every sheaf `F`,
  `(cohomologyTrace P R hP q).app F ≫ (cohomologyMap π R q).app F =
  ∑ γ : Γ, cohomologyMapWithCoefficients σ_γ R q ((deckCoeff P R γ).hom.app F)`.

## Proofs

`rightDerived_sum` and `rightDerived_nsmul` compute both sides on the chosen injective resolution
(`InjectiveResolution.rightDerived_app_eq`) and use additivity of the homology functor.

`cohomologyMap_cohomologyTrace`. The library's `cohomologyMap π R q` is the right derived
transformation of `sectionsMap π R` followed by `restrictionDerivedIso`; the isomorphisms cancel,
`NatTrans.rightDerived_comp` combines the two derived transformations, and
`sectionsMap_sectionTrace` with `rightDerived_nsmul` and `NatTrans.rightDerived_id` gives
`|Γ| • 𝟙`.

`cohomologyTrace_cohomologyMap`. Fix the injective resolution `I` of `F` and its restriction
`J` along `π`, which is again an injective resolution. Both maps are computed on these
resolutions (`cohomologyTrace_app_ofResolution`, `cohomologyMap_app_ofResolution`). On the
complexes, the trace followed by the restriction of sections is the sum of the deck section maps
(`sectionTrace_sectionsMap` applied termwise, with `mapHomologicalComplex_sum_app`), so after
taking homology the composite is a sum over `γ`. Each summand is the map
`cohomologyMapWithCoefficients σ_γ` computed on the resolutions `J` and `J`, with the cochain map
of `deckCoeff` as the comparison of resolutions
(`cohomologyMapWithCoefficients_ofResolutions`; its compatibility with the augmentations is the
naturality of `deckCoeff`).
