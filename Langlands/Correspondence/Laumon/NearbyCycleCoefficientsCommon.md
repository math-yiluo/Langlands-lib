# Reducing the nearby-cycle coefficient comparison to a direct image

Module `Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon`, namespace
`Langlands.Henniart.Laumon`. It reduces the invertibility of the coefficient comparison
`nearbyCyclesCoefficientMap` of the strict charts to that of a direct-image comparison along
the generic inclusion of the chart model. Its notation is that of
[the statement module](NearbyCycleCoefficients.md): a chart `f : X ⟶ Spec A` with base map
`ι : A →+* endStrictRing k`, the model `M = traitNearbyModel ι f` with maps `ε`, `j` and `i`,
the projection `p = strictChartProjection ι f`, `B^nr = strictChartPullback Λ ι f B`, and for
a coefficient change `a : Λ ⟶ Λ'` the derived extension of scalars `T_a`.

## Statements

- `isAffineHom_traitNearbyModel_j` (instance in `TraitNearbyModelAffine`). The generic inclusion `j` of
  `traitNearbyModel ι f` is an affine morphism.
- `quasiSeparated_traitNearbyModel_j` (instance). `j` is quasi-separated. With the previous
  instance, `j` is quasi-compact and quasi-separated, as the rational invertibility theorems of
  weil-conjectures require.
- `isIso_nearbyCyclesCoefficientMap_of_isIso`. For every coefficient change `a` and every
  complex `B` on `X` with `Λ`-coefficients, `nearbyCyclesCoefficientMap a f B` is an isomorphism
  if the direct-image comparison `derivedUpperStarExtendScalarsPushHom a j` is invertible at
  `Lε*(B^nr)`.
- `isGE_traitNearbyModel_input`. If `B` is bounded below (`B.IsGE d`), then so is
  `Lε*(B^nr)`, with the same bound.

## Proofs

`isAffineHom_traitNearbyModel_j`. By the definitions of
`Langlands.Correspondence.Laumon.NearbyCycles` and of the galois layer in weil-conjectures
(`SixFunctors.NearbyCycles.GaloisLayer`), `j` is the composite of two projections
`pullback.fst`. The first is the base change of `Spec` of the algebra map
`endUnramifiedField k ⟶ endGenericClosure k` along `strictChartGenericPoint ι f`. The second is
the base change of `strictTraitGenericPoint k` along `strictChartStructure ι f`. Each base
changes a morphism between affine schemes, which is affine (`isAffineHom_of_isAffine`). Affine
morphisms are stable under base change
(`MorphismProperty.IsStableUnderBaseChange.of_isPullback`, applied to the flipped pullback
square `IsPullback.of_hasPullback`) and under composition. The composite is stated with
`inferInstanceAs`, because instance search on `j` itself exceeds the heartbeat limit.

`quasiSeparated_traitNearbyModel_j`. An affine morphism is separated
(`IsSeparated.of_isAffineHom`), hence quasi-separated. Quasi-compactness comes from Mathlib's
instance for affine morphisms.

`isIso_nearbyCyclesCoefficientMap_of_isIso`. By the definitions in
`Langlands.Correspondence.Laumon.NearbyCycleCoefficients` and
`Langlands.Correspondence.Laumon.NearbySpecialization`, `nearbyCyclesCoefficientMap a f B` is
the composite of four maps:

1. the pullback isomorphism `derivedUpperStarExtendScalarsIso a i` at `Rj_* Lε* B^nr`;
2. `Li*` of the direct-image comparison `derivedUpperStarExtendScalarsPushHom a j` at
   `Lε*(B^nr)`;
3. `Li* Rj_*` of the pullback isomorphism `derivedUpperStarExtendScalarsIso a ε` at `B^nr`;
4. `Ψ_M` of the pullback isomorphism `derivedUpperStarExtendScalarsIso a p` at `B`.

After unfolding the two definitions, the maps 1, 3 and 4 are isomorphisms, being components of
natural isomorphisms or their images under functors. Map 2 is invertible by the hypothesis,
since functors preserve isomorphisms. The proof assembles the composite with
`IsIso.comp_isIso'` and names each isomorphism explicitly (`Iso.isIso_hom`). This route unfolds
the comparison directly; it does not go through the weil-conjectures theorem
`NearbyCyclesModel.isIso_extendScalarsComparison`, which states the same reduction for the
model's comparison map.

`isGE_traitNearbyModel_input`. The derived pullback of module objects preserves bounded below
complexes, by the weil-conjectures lemma `isGE_leftDerivedUpperStar_obj`
(`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeIntegralRational`).
Apply it to `p` and then to `ε`.

## Provenance

These are internal lemmas. They reduce `NearbyCyclesReductionStatement` and
`NearbyCyclesRationalizationStatement` to direct-image comparisons along `j`, following the
reduction described in the section "Statements" of `NearbyCycleCoefficients.md`. The pullback
isomorphisms are invertible for any coefficient change, so invertibility reduces to the
direct-image comparison for `j` at `Lε*(B^nr)`. The generic inclusion `j` is a base change of
`Spec Ω_s ⟶ Spec R^nr`, hence affine. For each of the four declarations of this module,
`#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
