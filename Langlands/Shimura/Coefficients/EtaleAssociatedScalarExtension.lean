import Langlands.Geometry.EtaleRestrictionCover
import Langlands.Geometry.EtaleScalarExtensionPullback
import Langlands.Geometry.EtaleSlice
import Langlands.Shimura.Coefficients.ConstantScalarCompatibility
import Langlands.Shimura.Coefficients.EtaleCoverComparisonProof

/-! # Scalar extension of associated sheaves on étale torsors -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtalePullback

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable (X : Scheme.{u}) {G : Type u} [Group G] (Y : Action X.Etale G)

local notation "J" => Scheme.smallEtaleTopology X
local notation "Z" => Y.V.left
set_option hygiene false in
local notation "res[" A "]" => restriction Y.V.hom (ModuleCat.{u} A)
local notation "slice[" A "]" => (EtaleSlice.moduleSheafEquivalence Y.V A).functor
set_option hygiene false in
local notation "loc[" A "]" => (J).overPullback (ModuleCat.{u} A) Y.V
local notation "E[" T "]" => sheafExtendScalars φ T
local notation "U[" T "]" => sheafExtensionUnit φ T
local notation "Res[" T "]" => sheafRestrictScalars φ T

private def restrictionAssociatedEvaluation (F : Action (ModuleSheaf X R) G) :
    res[R].obj (associated J Y F) ⟶ res[R].obj F.V :=
  slice[R].map (associatedEvaluation J Y F)

private theorem isIso_restrictionAssociatedEvaluation (hY : IsFiniteGeometricTorsor X Y)
    (F : Action (ModuleSheaf X R) G) :
    IsIso (restrictionAssociatedEvaluation X Y F) := by
  have (V : (Over Y.V)ᵒᵖ) : IsIso ((associatedEvaluation J Y F).hom.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (associatedEvaluation_bijective J Y F V.unop
        (etaleTorsorSectionSplitting X G Y hY R F.V V.unop))
  have := NatIso.isIso_of_isIso_app (associatedEvaluation J Y F).hom
  have : IsIso (associatedEvaluation J Y F) := (ObjectProperty.isIso_hom_iff _).1 inferInstance
  exact inferInstanceAs (IsIso (slice[R].map (associatedEvaluation J Y F)))

private theorem restrictionAssociatedEvaluation_unit (F : Action (ModuleSheaf X R) G) :
    res[R].map (U[X].app (associated J Y F) ≫
        Res[X].map ((associatedExtendScalarsComparison φ X Y).app F)) ≫
      Res[Z].map (restrictionAssociatedEvaluation X Y ((E[X].mapAction G).obj F)) =
    restrictionAssociatedEvaluation X Y F ≫ res[R].map (U[X].app F.V) := by
  let F' := (E[X].mapAction G).obj F
  let c := (associatedExtendScalarsComparison φ X Y).app F
  let a := U[X].app (associated J Y F)
  let b := U[X].app F.V
  have hEval :
      loc[R].map (a ≫ Res[X].map c) ≫
          (sheafCompose ((J).over Y.V) (ModuleCat.restrictScalars.{u} φ)).map
            (associatedEvaluation J Y F') =
        associatedEvaluation J Y F ≫ loc[R].map b := by
    change loc[R].map (a ≫ Res[X].map c) ≫
        (loc[R].map (Res[X].map (inclusion J Y F')) ≫
          (sheafCompose ((J).over Y.V) (ModuleCat.restrictScalars.{u} φ)).map
            (productEvaluation J Y F'.V)) = _
    rw [← Category.assoc, ← loc[R].map_comp, Category.assoc, ← Res[X].map_comp,
      associatedExtendScalarsComparison_unit_inclusion]
    rw [loc[R].map_comp, Category.assoc]
    change loc[R].map (inclusion J Y F) ≫
        loc[R].map ((productSheaf J Y.V).map b) ≫
          productEvaluation J Y (Res[X].obj F'.V) = _
    exact (congrArg (fun t => loc[R].map (inclusion J Y F) ≫ t)
      (productEvaluation_natural J Y b)).trans (Category.assoc _ _ _).symm
  have h := congrArg (fun k => slice[R].map k) hEval
  simp only [Functor.map_comp] at h
  exact h

/-- The canonical scalar extension map on associated sheaves is invertible for a
finite geometric étale torsor. The unit identifies it after restriction with
extension of the tautological evaluation. -/
theorem isIso_associatedExtendScalarsComparison (hY : IsFiniteGeometricTorsor X Y)
    (F : Action (ModuleSheaf X R) G) :
    IsIso ((associatedExtendScalarsComparison φ X Y).app F) := by
  let A := associated J Y F
  let F' := (E[X].mapAction G).obj F
  let c := (associatedExtendScalarsComparison φ X Y).app F
  let p := sheafExtendScalarsPullbackIso φ Y.V.hom
  let e := restrictionAssociatedEvaluation X Y F
  let e' := restrictionAssociatedEvaluation X Y F'
  have : IsIso e := isIso_restrictionAssociatedEvaluation X Y hY F
  have : IsIso e' := isIso_restrictionAssociatedEvaluation X Y hY F'
  refine EtaleRestrictionCover.isIso_of_restrictionFamily (fun _ : Unit => Y.V)
    (etale_coversTop_of_surjective Y.V hY.2.2.1) c fun _ => ?_
  have h : p.inv.app A ≫ res[S].map c ≫ e' = E[Z].map e ≫ p.inv.app F.V := by
    apply ((sheafExtendRestrictScalarsAdj φ Z).homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    change (U[Z].app (res[R].obj A) ≫ Res[Z].map (p.inv.app A)) ≫
        Res[Z].map (res[S].map c) ≫ Res[Z].map e' =
      U[Z].app (res[R].obj A) ≫ Res[Z].map (E[Z].map e) ≫ Res[Z].map (p.inv.app F.V)
    have hp (B : ModuleSheaf X R) :
        U[Z].app (res[R].obj B) ≫ Res[Z].map (p.inv.app B) =
          res[R].map (U[X].app B) := by
      have hb : res[R].map (U[X].app B) ≫ Res[Z].map (p.hom.app B) =
          U[Z].app (res[R].obj B) := sheafExtensionUnit_pullback φ Y.V.hom B
      rw [← hb, Category.assoc, ← Res[Z].map_comp,
        Iso.hom_inv_id_app, Res[Z].map_id]
      exact Category.comp_id _
    rw [hp, ← Category.assoc]
    change (res[R].map (U[X].app A) ≫ res[R].map (Res[X].map c)) ≫ Res[Z].map e' = _
    rw [← res[R].map_comp]
    have hEval := restrictionAssociatedEvaluation_unit φ X Y F
    exact hEval.trans (by
      change e ≫ res[R].map (U[X].app F.V) =
        U[Z].app (res[R].obj A) ≫ Res[Z].map (E[Z].map e) ≫ Res[Z].map (p.inv.app F.V)
      have hn : e ≫ U[Z].app (res[R].obj F.V) =
          U[Z].app (res[R].obj A) ≫ Res[Z].map (E[Z].map e) := U[Z].naturality e
      rw [← Category.assoc, ← hn, Category.assoc, hp])
  have : IsIso (p.inv.app A ≫ res[S].map c ≫ e') := by
    rw [h]
    infer_instance
  have : IsIso (res[S].map c ≫ e') := IsIso.of_isIso_comp_left (p.inv.app A) _
  exact IsIso.of_isIso_comp_right _ e'

/-- For constant coefficients, the tensor comparison is the same invertible
associated map followed by the constant-sheaf scalar comparison. -/
theorem isIso_constantAssociatedExtendScalarsComparison (hY : IsFiniteGeometricTorsor X Y)
    (M : Action (ModuleCat.{u} R) G) :
    IsIso ((constantAssociatedExtendScalarsComparison φ X Y).app M) := by
  have := isIso_associatedExtendScalarsComparison φ X Y hY
    (((constantSheaf J (ModuleCat.{u} R)).mapAction G).obj M)
  dsimp only [constantAssociatedExtendScalarsComparison, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end Langlands.Shimura.Coefficients
