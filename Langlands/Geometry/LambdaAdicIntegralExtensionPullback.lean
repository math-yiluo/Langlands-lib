/- The pushforward comparison follows `ModuleObject/FiniteComparison/UpperStar.lean`
in Weil Conjectures, commit a25955cde4f85f67bef3149a6efc3efe20c22132, under Apache 2.0.
Copyright (c) 2026 Claude. All rights reserved.
Modified in the Library to apply to integral coefficient extension and its right adjoint. -/
import Langlands.Geometry.LambdaAdicStandardTowerLimit
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStar

/-!
# Pullback of the integral coefficient extension

The right adjoint of integral coefficient extension reads the action of the constant scalars.
Their action commutes with pushforward, so integral coefficient extension commutes with pullback.
-/

universe u

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry
open EtaleCoefficientUniverseLift

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
variable (P : CoefficientPresentation ℓ 𝒪 K)

private abbrev StageRing :=
  ULift.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)

private abbrev stageLiftEquiv : StageRing P ≃+* LiftRing 𝒪 :=
  (ULift.ringEquiv.trans P.integerEquiv.symm).trans ULift.ringEquiv.symm

private def integralRestriction (X : Scheme.{u}) :
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) ⥤
      Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (StageRing P)) :=
  Mod.comap (discreteToIntegral P X) ⋙ Sheaf.modToSheafModule _ _

private def restrictToLiftedRing (X : Scheme.{u}) :
    Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (StageRing P)) ⥤
      Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (LiftRing 𝒪)) :=
  sheafCompose _ (ModuleCat.restrictScalars (stageLiftEquiv P).symm.toRingHom)

private def integralExtensionAdjunction (X : Scheme.{u}) :
    proEtaleIntegralExtension P X ⊣ integralRestriction P X ⋙ restrictToLiftedRing P X :=
  (sheafComposeAdjunction (Scheme.ProEt.topology X)
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u + 1, u + 1, u + 1}
        (stageLiftEquiv P)).toAdjunction).comp
    ((Sheaf.modConstRingSheafEquivalence (Scheme.ProEt.topology X) (StageRing P)).symm.toAdjunction.comp
      (Mod.extendRestrictAdjunction (discreteToIntegral P X)))

private def integralConstantSection (X : Scheme.{u}) (t : StageRing P) :
    𝟙_ (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) ⟶ integralRing P X :=
  Sheaf.constRingSheafSection (Scheme.ProEt.topology X) t ≫ discreteToIntegral P X

private lemma integralRestriction_smul (X : Scheme.{u})
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X))
    (U : X.ProEtᵒᵖ) (t : StageRing P) (y : ((integralRestriction P X).obj M).obj.obj U) :
    t • y = (Mod.globalSmul (integralConstantSection P X t) M).hom.app U y := by
  have h := Sheaf.modSmul_modToPresheafMod
    ((Mod.comap (discreteToIntegral P X)).obj M) U t y
  rw [Mod.globalSmul_comap] at h
  exact h

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private lemma integralConstantSection_smul_lowerStar (t : StageRing P)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X)) :
    Mod.globalSmul (integralConstantSection P Y t)
        ((ProEtale.CondensedRing.lowerStar (Profinite.integersRingObj ℓ P.stage) f).obj M) =
      (ProEtale.lowerStar Ab.{u + 1} f).map (Mod.globalSmul (integralConstantSection P X t) M) := by
  let := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  let : IsTopologicalRing (PadicAlgCl.integers ℓ P.stage.1) :=
    PadicAlgCl.isTopologicalRing_integers ℓ P.stage.1
  obtain ⟨t⟩ := t
  have section_eq (Z : Scheme.{u}) :=
    let h := ProEtale.constRingSheafSection_comp_constRingSheafToCondensedRingObj
      Z (PadicAlgCl.integers ℓ P.stage.1) t
    show integralConstantSection P Z ⟨t⟩ = _ from h
  rw [section_eq Y, section_eq X]
  exact ProEtale.globalSmul_lowerStar_obj f (PadicAlgCl.integers ℓ P.stage.1) t M

set_option backward.isDefEq.respectTransparency false in
private def integralRestrictionLowerStarIso :
    ProEtale.CondensedRing.lowerStar (Profinite.integersRingObj ℓ P.stage) f ⋙
        integralRestriction P Y ≅
      integralRestriction P X ⋙ ProEtale.lowerStar (ModuleCat.{u + 1} (StageRing P)) f :=
  Sheaf.natIsoMkOfSheafCompose
    (F₁ := ProEtale.CondensedRing.lowerStar (Profinite.integersRingObj ℓ P.stage) f ⋙
      integralRestriction P Y)
    (F₂ := integralRestriction P X ⋙ ProEtale.lowerStar (ModuleCat.{u + 1} (StageRing P)) f)
    (fun M ↦ Iso.refl _)
    (fun M U t y ↦ by
      have hY := integralRestriction_smul P Y
        ((ProEtale.CondensedRing.lowerStar (Profinite.integersRingObj ℓ P.stage) f).obj M) U t y
      rw [integralConstantSection_smul_lowerStar, ProEtale.lowerStar_map_hom_app] at hY
      have hX := integralRestriction_smul P X M
        (op ((MorphismProperty.Over.pullback @WeaklyEtale ⊤ f).obj U.unop)) t
      exact hY.trans (hX y).symm)
    (fun φ ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)

private def integralExtensionRightAdjointLowerStarIso :
    ProEtale.CondensedRing.lowerStar (Profinite.integersRingObj ℓ P.stage) f ⋙
        (integralRestriction P Y ⋙ restrictToLiftedRing P Y) ≅
      (integralRestriction P X ⋙ restrictToLiftedRing P X) ⋙
        ProEtale.lowerStar (ModuleCat.{u + 1} (LiftRing 𝒪)) f :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (integralRestrictionLowerStarIso P f) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (integralRestriction P X)
      (show ProEtale.lowerStar (ModuleCat.{u + 1} (StageRing P)) f ⋙ restrictToLiftedRing P Y ≅
        restrictToLiftedRing P X ⋙ ProEtale.lowerStar (ModuleCat.{u + 1} (LiftRing 𝒪)) f from
        Iso.refl _) ≪≫
    (Functor.associator _ _ _).symm

/-- Extension from lifted pro-étale sheaves to condensed integral modules commutes with
inverse image along a morphism of schemes. -/
def proEtaleIntegralExtensionUpperStarIso :
    proEtaleIntegralExtension P Y ⋙
        ProEtale.CondensedRing.upperStar (Profinite.integersRingObj ℓ P.stage) f ≅
      ProEtale.upperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) f ⋙ proEtaleIntegralExtension P X :=
  (conjugateIsoEquiv
    ((ProEtale.upperStarLowerStarAdjunction _ f).comp (integralExtensionAdjunction P X))
    ((integralExtensionAdjunction P Y).comp
      (ProEtale.CondensedRing.upperStarLowerStarAdjunction (Profinite.integersRingObj ℓ P.stage) f))).symm
    (integralExtensionRightAdjointLowerStarIso P f).symm

end

end Langlands.Geometry.LambdaAdicRealization
