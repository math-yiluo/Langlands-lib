# The generic inclusion of the trait model of a strict chart is affine

Module `Langlands.Correspondence.Laumon.TraitNearbyModelAffine`. It imports
`Langlands.Correspondence.Laumon.NearbyCycles` and proves one instance, in the namespace
`Langlands.Henniart.Laumon`.

## Statement

For a field `k`, a commutative ring `A`, a ring homomorphism `ι : A →+* endStrictRing k` and a
morphism of schemes `f : X ⟶ Spec A`,

    instance isAffineHom_traitNearbyModel_j : IsAffineHom (traitNearbyModel ι f).j

The model `traitNearbyModel ι f` (module `Langlands.Correspondence.Laumon.NearbyCycles`) is the
Galois layer of the model `strictChartModel ι f` of the strict chart `X^nr = X ×_S S^nr`
along `Spec Ω_s ⟶ Spec K^nr`. Its generic object is the geometric generic fibre
`(X^nr ×_{S^nr} Spec K^nr) ×_{Spec K^nr} Spec Ω_s`, and its morphism `j` to `X^nr` is the composite
of the two first projections

    (X^nr ×_{S^nr} Spec K^nr) ×_{Spec K^nr} Spec Ω_s ⟶ X^nr ×_{S^nr} Spec K^nr ⟶ X^nr.

An affine morphism is quasi-compact and quasi-separated, so with this instance Lean also finds
`QuasiCompact (traitNearbyModel ι f).j` and `QuasiSeparated (traitNearbyModel ι f).j`. These are
the hypotheses on `j` under which the weil-conjectures package proves the invertibility of the
pushforward exchange of nearby cycles of a proper morphism of models
(`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient`).

## Proof

After unfolding `traitNearbyModel`, `NearbyCyclesModel.galoisLayer` and `strictChartModel`, the
morphism `j` is the composite `pullback.fst _ _ ≫ pullback.fst _ _` above.

- The first projection `(X^nr ×_{S^nr} Spec K^nr) ×_{Spec K^nr} Spec Ω_s ⟶ X^nr ×_{S^nr} Spec K^nr`
  is the base change of `Spec Ω_s ⟶ Spec K^nr` along `strictChartGenericPoint ι f`.
- The first projection `X^nr ×_{S^nr} Spec K^nr ⟶ X^nr` is the base change of the generic point
  `strictTraitGenericPoint k : Spec K^nr ⟶ S^nr` along `strictChartStructure ι f`.

The two morphisms `Spec Ω_s ⟶ Spec K^nr` and `Spec K^nr ⟶ S^nr` are morphisms between affine
schemes, hence affine (`isAffineHom_of_isAffine`). Affine morphisms are stable under base change;
the proof applies `MorphismProperty.of_isPullback` with `P := @IsAffineHom` to the flipped
pullback squares `IsPullback.of_hasPullback`, so that the base-change instance of `IsAffineHom`
is used directly. The composite of the two affine projections is affine, which `infer_instance`
finds.
