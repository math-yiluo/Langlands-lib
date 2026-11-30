import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# The generic inclusion of the trait model of a strict chart is affine

The geometric generic fibre of `traitNearbyModel ι f` is the base change of the generic fibre
`X^nr ×_{S^nr} Spec K^nr` of the strict chart along `Spec Ω_s ⟶ Spec K^nr`, and its inclusion `j`
is the composite of the two first projections. Both are base changes of morphisms of affine
schemes (`Spec Ω_s ⟶ Spec K^nr` and `Spec K^nr ⟶ S^nr`), hence affine, so `j` is affine, and
therefore quasi-compact and quasi-separated.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The inclusion of the geometric generic fibre of the trait model of a strict chart is an affine
morphism. -/
instance isAffineHom_traitNearbyModel_j : IsAffineHom (traitNearbyModel ι f).j := by
  dsimp only [traitNearbyModel, NearbyCyclesModel.galoisLayer, strictChartModel]
  have e₁ : IsAffineHom (Spec.map (CommRingCat.ofHom
      (algebraMap (endUnramifiedField k) (endGenericClosure k)))) := isAffineHom_of_isAffine _
  have e₂ : IsAffineHom (strictTraitGenericPoint k) := isAffineHom_of_isAffine _
  have h₁ : IsAffineHom (pullback.fst (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback _ _).flip e₁
  have h₂ : IsAffineHom (pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback _ _).flip e₂
  infer_instance

end Langlands.Henniart.Laumon
