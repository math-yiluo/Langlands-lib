import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import Langlands.Correspondence.Laumon.ExtendScalarsPushComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeIntegralRational

/-!
# Reducing the nearby-cycle coefficient comparison to a direct image

`nearbyCyclesCoefficientMap a f B` is invertible once the direct-image comparison
`derivedUpperStarExtendScalarsPushHom a j` along the generic inclusion `j` of
`traitNearbyModel ι f` is invertible at `Lε^*(B^nr)`. The morphism `j` is affine, and
`Lε^*(B^nr)` is bounded below when `B` is.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The generic inclusion `j` of the nearby-cycles model of the chart is affine: it is the
composite of two base changes of morphisms of affine schemes. -/
instance isAffineHom_traitNearbyModel_j : IsAffineHom (traitNearbyModel ι f).j := by
  have h₁ : IsAffineHom (pullback.fst (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback _ _).flip (isAffineHom_of_isAffine _)
  have h₂ : IsAffineHom (pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback _ _).flip (isAffineHom_of_isAffine _)
  exact inferInstanceAs (IsAffineHom (pullback.fst (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
    pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)))

/-- The generic inclusion `j` of the nearby-cycles model of the chart is quasi-separated, being
affine. -/
instance quasiSeparated_traitNearbyModel_j : QuasiSeparated (traitNearbyModel ι f).j :=
  have : IsSeparated (traitNearbyModel ι f).j := IsSeparated.of_isAffineHom _
  inferInstance

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- The coefficient comparison of nearby cycles is invertible at `B` once the direct-image
comparison along the generic inclusion `j` is invertible at `Lε^*(B^nr)`. -/
theorem isIso_nearbyCyclesCoefficientMap_of_isIso
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (h : IsIso ((derivedUpperStarExtendScalarsPushHom a (traitNearbyModel ι f).j).app
      (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)))) :
    IsIso (nearbyCyclesCoefficientMap (ι := ι) a f B) := by
  unfold nearbyCyclesCoefficientMap chartNearbyCyclesCoefficientMap
  exact IsIso.comp_isIso' (IsIso.comp_isIso'
    (Iso.isIso_hom ((derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).app _))
    (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (Iso.isIso_hom (Functor.mapIso _ (Functor.mapIso _
        ((derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).ε).app _))))))
    (Iso.isIso_hom (((traitNearbyModel ι f).nearbyCycles Λ').mapIso
      ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).app B)))

/-- The input `Lε^*(B^nr)` of the direct image is bounded below when `B` is. -/
theorem isGE_traitNearbyModel_input
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (d : ℤ) [B.IsGE d] :
    (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)).IsGE d :=
  have := isGE_leftDerivedUpperStar_obj Λ (strictChartProjection ι f) B d
  isGE_leftDerivedUpperStar_obj Λ (traitNearbyModel ι f).ε (strictChartPullback Λ ι f B) d

end Langlands.Henniart.Laumon
