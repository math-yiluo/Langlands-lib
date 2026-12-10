import Langlands.Geometry.LambdaAdicDerivedPullbackCoherence
import Langlands.Geometry.PullbackComparisonMates
import WeilConjectures.SixFunctors.ProEtale.Comparison.LowerStarCoherence

/-! # Composition of the finite-level pullback comparison after universe lift -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalCategory
open scoped CategoryTheory.Functor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open PullbackFamily

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

private abbrev LiftedModule (R : Type u) [CommRing R] :=
  ModuleCat.{u + 1} (ULift.{u + 1} R)

private noncomputable abbrev levelCondensedRing := Profinite.integersRingObj.{u} ℓ P.stage

local notation "A" => LiftedModule 𝒪
local notation "Λ" => levelCondensedRing P

/-- Inverse images of étale sheaves with lifted coefficients and their composition comparisons. -/
noncomputable def liftedEtalePullbackData (R : Type u) [CommRing R] :
    Data (fun X : Scheme.{u} ↦ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R))) where
  pull f := Etale.upperStar _ f
  idIso X := Etale.upperStarId _ X
  compIso f g := Etale.upperStarComp _ f g

private noncomputable def liftedEtaleAdjointData (R : Type u) [CommRing R] :
    AdjointData (liftedEtalePullbackData R) where
  right :=
    { pull f := Etale.lowerStar _ f.unop
      idIso X := Etale.lowerStarId _ X.unop
      compIso f g := (Etale.lowerStarComp _ g.unop f.unop).symm }
  adj {_ _} f := Etale.upperStarLowerStarAdjunction _ f
  conjugateComp {_ _ _} f g := congrArg Iso.hom (Etale.conjugateIsoEquiv_upperStarComp _ f g)

private noncomputable def condensedAdjointData : AdjointData (condensedPullbackData Λ) where
  right :=
    { pull f := lowerStar Λ f.unop
      idIso X := lowerStarId Λ X.unop
      compIso f g := (lowerStarComp Λ g.unop f.unop).symm }
  adj {_ _} f := upperStarLowerStarAdjunction Λ f
  conjugateComp {_ _ _} f g := congrArg Iso.hom (conjugateIsoEquiv_upperStarComp Λ f g)

private noncomputable def liftedProEtalePushforwardData (R : Type u) [CommRing R] :
    Data (fun X : Scheme.{u}ᵒᵖ ↦
      Sheaf (Scheme.ProEt.topology X.unop) (ModuleCat.{u + 1} (ULift.{u + 1} R))) where
  pull f := ProEtale.lowerStar _ f.unop
  idIso X := ProEtale.lowerStarId _ X.unop
  compIso f g := (ProEtale.lowerStarComp _ g.unop f.unop).symm

private noncomputable abbrev liftedDiscreteModules (X : Scheme.{u}) :
    CoefficientModules Λ X ⥤ Sheaf (Scheme.ProEt.topology X) A :=
  discreteModules P X ⋙ sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).symm.toRingHom)

private noncomputable def discretePushforwardComparison :
    Comparison (condensedAdjointData P).right (liftedProEtalePushforwardData 𝒪)
      (fun X ↦ liftedDiscreteModules P X.unop) := fun {_ _} f ↦
  Functor.whiskerRight (pushforwardDiscreteIso P f.unop).inv
    (sheafCompose _ (ModuleCat.restrictScalars (levelRingEquiv P).symm.toRingHom))

private noncomputable def sitePushforwardComparison :
    Comparison (liftedProEtalePushforwardData 𝒪) (liftedEtaleAdjointData 𝒪).right
      (fun X ↦ ProEtale.comparisonLowerStar A X.unop) := fun {_ _} f ↦
  (ProEtale.lowerStarCompComparisonLowerStarIso f.unop A).inv

private theorem sitePushforwardComparison_comp :
    Comparison.RespectsComposition (sitePushforwardComparison (𝒪 := 𝒪)) := by
  intro X Y Z f g M
  exact (ProEtale.lowerStarCompComparisonLowerStarIso_inv_app_comp A g.unop f.unop M).symm

private theorem condensedLowerStarComp_inv_app_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : CoefficientModules Λ X) :
    ((lowerStarComp Λ f g).inv.app M).hom =
      (ProEtale.lowerStarComp Ab.{u + 1} f g).inv.app M.X := by
  apply (cancel_mono ((ProEtale.lowerStarComp Ab.{u + 1} f g).hom.app M.X)).mp
  rw [← lowerStarComp_hom_app_hom, ← Mod.comp_hom', Iso.inv_hom_id_app, Mod.id_hom',
    lowerStarComp_hom_app_hom, Iso.inv_hom_id_app]
  rfl

private theorem discretePushforwardComparison_comp :
    Comparison.RespectsComposition (discretePushforwardComparison P) := by
  intro X Y Z f g M
  ext U x
  change (((lowerStarComp Λ g.unop f.unop).inv.app M).hom.hom.app U) x =
    (((ProEtale.lowerStarComp A g.unop f.unop).inv.app
      ((liftedDiscreteModules P Z.unop).obj M)).hom.app U) x
  rw [condensedLowerStarComp_inv_app_hom, ProEtale.lowerStarComp_inv_app_hom_app,
    ProEtale.lowerStarComp_inv_app_hom_app]
  rfl

/-- The finite-level comparison between pullback of a realization and realization of a
pullback, after lifting the coefficient universe. -/
noncomputable def levelTailComparison :
    Comparison (liftedEtalePullbackData 𝒪) (condensedPullbackData Λ) (levelTail P) :=
  fun {_ _} f ↦ (levelTailUpperStarIso P f).inv

private theorem levelTailComparison_conjugate :
    Comparison.conjugate (liftedEtaleAdjointData 𝒪) (condensedAdjointData P)
        (levelTailAdjunction P) (levelTailComparison P) =
      Comparison.comp (discretePushforwardComparison P) (sitePushforwardComparison (𝒪 := 𝒪)) := by
  funext X Y f
  let e := conjugateIsoEquiv
    ((levelTailAdjunction P X.unop).comp (upperStarLowerStarAdjunction Λ f.unop))
    ((Etale.upperStarLowerStarAdjunction A f.unop).comp (levelTailAdjunction P Y.unop))
  change (e (e.symm (levelTailRightPushforwardIso P f.unop))).inv = _
  rw [e.apply_symm_apply]
  rfl

/-- The comparison after the universe lift is compatible with composition of pullbacks. -/
theorem levelTailComparison_respectsComposition :
    Comparison.RespectsComposition (levelTailComparison P) := by
  apply Comparison.respectsComposition_of_conjugate (liftedEtaleAdjointData 𝒪)
    (condensedAdjointData P) (levelTailAdjunction P)
  rw [levelTailComparison_conjugate]
  exact Comparison.comp_respectsComposition (discretePushforwardComparison_comp P)
    sitePushforwardComparison_comp

end Langlands.Geometry.LambdaAdicRealization
