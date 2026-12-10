import Langlands.Geometry.EtaleInverseImageScalarRestrictionComparison
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationScalars

/-! # Scalar projections evaluated after étale inverse image -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction

universe u

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X Z : Scheme.{u}} (f : Z ⟶ X) [Etale f]

local notation "ModR" => ModuleCat.{u} R
local notation "ModS" => ModuleCat.{u} S
local notation "res" => ModuleCat.restrictScalars.{u} φ
local notation "IR" => inverseImage f R
local notation "IS" => inverseImage f S
local notation "rR" => EtalePullback.restriction f ModR
local notation "rS" => EtalePullback.restriction f ModS
local notation "γ" T:max => constantRestrictScalarsIso (Scheme.smallEtaleTopology T) φ
local notation "cR" => EtalePullback.constantPullbackIso f ModR
local notation "cS" => EtalePullback.constantPullbackIso f ModS
local notation "t" T:max A:max M:max =>
  toSheafify (Scheme.smallEtaleTopology T) ((Functor.const (T).Etaleᵒᵖ).obj (M : A))

private theorem restrict_constant_unit (T : Scheme.{u}) (M : ModS) (Q : T.Etale) :
    (res).map ((t T ModS M).app (op Q)) ≫ ((γ T).hom.app M).hom.app (op Q) =
      (t T ModR ((res).obj M)).app (op Q) := by
  have h := congrArg (fun r => r.app (op Q))
    (constantRestrictScalarsIso_toSheafify T.smallEtaleTopology φ M)
  exact h.trans (Category.id_comp _)

private theorem restrict_constant_inv_unit (T : Scheme.{u}) (M : ModS) (Q : T.Etale) :
    (t T ModR ((res).obj M)).app (op Q) ≫ ((γ T).inv.app M).hom.app (op Q) =
      (res).map ((t T ModS M).app (op Q)) := by
  rw [← restrict_constant_unit φ T M Q, Category.assoc]
  have h := congrArg (fun a => a.hom.app (op Q)) ((γ T).hom_inv_id_app M)
  change ((γ T).hom.app M).hom.app (op Q) ≫ ((γ T).inv.app M).hom.app (op Q) = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _

/-- In the constant coefficient sheaf, restricting the ring and restricting
the étale site commute under the canonical isomorphisms. -/
@[reassoc]
theorem constantPullbackIso_restrictScalars (M : ModS) :
    (sheafRestrictScalars φ Z).map ((cS).hom.app M) ≫ (γ Z).hom.app M =
      (rR).map ((γ X).hom.app M) ≫ (cR).hom.app ((res).obj M) := by
  have h : (rR).map ((γ X).inv.app M) ≫
        (sheafRestrictScalars φ Z).map ((cS).hom.app M) =
      (cR).hom.app ((res).obj M) ≫ (γ Z).inv.app M := by
    apply EtalePullback.constantPullback_hom_ext f ModR ((res).obj M)
    apply NatTrans.ext
    funext V
    let U := (EtalePullback.siteMap f).obj V.unop
    have hR := congrArg (fun a => a.app V)
      (EtalePullback.constantPullbackIso_hom_unit f ModR ((res).obj M))
    have hS := congrArg (fun a => a.app V)
      (EtalePullback.constantPullbackIso_hom_unit f ModS M)
    change (t X ModR ((res).obj M)).app (op U) ≫
        ((cR).hom.app ((res).obj M)).hom.app V =
      (t Z ModR ((res).obj M)).app V at hR
    change (t X ModS M).app (op U) ≫ ((cS).hom.app M).hom.app V =
      (t Z ModS M).app V at hS
    change (t X ModR ((res).obj M)).app (op U) ≫
      ((γ X).inv.app M).hom.app (op U) ≫ (res).map (((cS).hom.app M).hom.app V) =
      (t X ModR ((res).obj M)).app (op U) ≫
        ((cR).hom.app ((res).obj M)).hom.app V ≫ ((γ Z).inv.app M).hom.app V
    rw [← Category.assoc, restrict_constant_inv_unit, ← Functor.map_comp, hS,
      ← Category.assoc, hR]
    exact (restrict_constant_inv_unit φ Z M V.unop).symm
  apply (cancel_epi ((rR).map ((γ X).inv.app M))).mp
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id_app,
    ← (rR).map_comp_assoc, Iso.inv_hom_id_app, (rR).map_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {F : Sheaf X.smallEtaleTopology ModR} {B : Sheaf X.smallEtaleTopology ModS}

/-- Pull back a morphism out of scalar extension and put the tensor
extension on the pulled-back source. -/
def inverseImageScalarProjection (q : (sheafExtendScalars φ X).obj F ⟶ B) :
    (sheafExtendScalars φ Z).obj ((IR).obj F) ⟶ (IS).obj B :=
  (inverseImageExtendScalarsIso φ f).inv.app F ≫ (IS).map q

private theorem inverseImageScalarProjection_unit_restriction
    (q : (sheafExtendScalars φ X).obj F ⟶ B) :
    inverseImageScalarUnit φ f F ≫
          (sheafRestrictScalars φ Z).map
            ((IS).map q ≫ (inverseImageIsoRestriction f S).hom.app B) =
      (inverseImageIsoRestriction f R).hom.app F ≫
        (rR).map ((sheafExtensionUnit φ X).app F ≫ (sheafRestrictScalars φ X).map q) := by
  let e := (inverseImageIsoRestriction f R).hom
  let d := (inverseImageIsoRestriction f S).hom
  let p := (sheafExtendScalarsPullbackIso φ f).app F
  let κ := (inverseImageExtendScalarsIso φ f).app F
  let U := sheafExtensionUnit φ Z
  let E := sheafExtendScalars φ Z
  let Res := sheafRestrictScalars φ Z
  have hs := congrArg (fun a => a.app F) (inverseImageExtendScalarsIso_restriction φ f)
  change κ.hom ≫ E.map (e.app F) =
    d.app ((sheafExtendScalars φ X).obj F) ≫ p.hom at hs
  have hd : κ.inv ≫
      d.app ((sheafExtendScalars φ X).obj F) =
        E.map (e.app F) ≫ p.inv := by
    apply (cancel_mono p.hom).mp
    rw [Category.assoc, Category.assoc, ← hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hn : (IS).map q ≫ d.app B =
      d.app ((sheafExtendScalars φ X).obj F) ≫ (rS).map q := d.naturality q
  have hu : e.app F ≫ U.app ((rR).obj F) =
      U.app ((IR).obj F) ≫ Res.map (E.map (e.app F)) := U.naturality (e.app F)
  have hp : U.app ((rR).obj F) ≫ Res.map p.inv =
      (rR).map ((sheafExtensionUnit φ X).app F) := by
    rw [← sheafExtensionUnit_pullback φ f F]
    change (_ ≫ Res.map p.hom) ≫ Res.map p.inv = _
    rw [Category.assoc, ← Res.map_comp, Iso.hom_inv_id, Res.map_id, Category.comp_id]
  unfold inverseImageScalarUnit
  change (U.app ((IR).obj F) ≫ Res.map κ.inv) ≫ Res.map ((IS).map q ≫ d.app B) = _
  rw [hn]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Res.map_comp_assoc, hd, Res.map_comp]
  simp only [Category.assoc, reassoc_of% hu.symm, reassoc_of% hp]
  rfl

variable {G : Type u} [Group G] (Y : Action X.Etale G)
variable (M : Action ModR G) {N : Action ModS G}
variable (q : ((ModuleCat.extendScalars.{u, u, u} φ).mapAction G).obj M ⟶ N)
variable {Q : Z.Etale} (b : Q ⟶ (etaleObjectPullback f).obj Y.V)

local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "B" => (etaleAssociatedFunctor X Y).obj N
local notation "coef" => (constantAssociatedExtendScalarsComparison φ X Y).app M ≫
  (etaleAssociatedFunctor X Y).map q
local notation "η" => sheafExtensionUnit φ Z
local notation "Const" => constantSheaf Z.smallEtaleTopology ModR

/-- The pulled-back scalar projection has the same adjoint coefficient
map in a frame of the pulled-back cover. -/
@[reassoc]
theorem inverseImageScalarProjection_sectionEvaluation :
    ((η).app ((IR).obj A)).hom.app (op Q) ≫
        (res).map ((inverseImageScalarProjection φ f (coef)).hom.app (op Q)) ≫
        (res).map (inverseImageAssociatedSectionEvaluation f Y N b) ≫
        ((γ Z).hom.app N.V).hom.app (op Q) =
      inverseImageAssociatedSectionEvaluation f Y M b ≫
        ((Const).map ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv
          M.V N.V q.hom)).hom.app (op Q) := by
  let U := (EtalePullback.siteMap f).obj Q
  let a := (EtalePullback.siteMap f).map b ≫ etalePullbackProjection f Y.V
  let r := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv M.V N.V q.hom
  have hu := congrArg (fun k => k.hom.app (op Q))
    (inverseImageScalarProjection_unit_restriction φ f (coef))
  change ((η).app ((IR).obj A)).hom.app (op Q) ≫
      (res).map ((inverseImageScalarProjection φ f (coef)).hom.app (op Q)) ≫
        (res).map (((inverseImageIsoRestriction f S).hom.app B).hom.app (op Q)) =
    ((inverseImageIsoRestriction f R).hom.app A).hom.app (op Q) ≫
      ((sheafExtensionUnit φ X).app A).hom.app (op U) ≫
      (res).map ((coef).hom.app (op U)) at hu
  have hc := congrArg (fun k => k.hom.app (op Q)) (constantPullbackIso_restrictScalars φ f N.V)
  change (res).map (((cS).hom.app N.V).hom.app (op Q)) ≫
      ((γ Z).hom.app N.V).hom.app (op Q) =
    ((γ X).hom.app N.V).hom.app (op U) ≫ ((cR).hom.app ((res).obj N.V)).hom.app (op Q) at hc
  have hn := congrArg (fun k => k.hom.app (op Q)) ((cR).hom.naturality r)
  change ((constantSheaf X.smallEtaleTopology ModR).map r).hom.app (op U) ≫
      ((cR).hom.app ((res).obj N.V)).hom.app (op Q) =
    ((cR).hom.app M.V).hom.app (op Q) ≫ ((Const).map r).hom.app (op Q) at hn
  rw [inverseImageAssociatedSectionEvaluation_etale, inverseImageAssociatedSectionEvaluation_etale]
  change _ ≫ _ ≫ (res).map (_ ≫ etaleAssociatedSectionEvaluation Y N U a ≫ _) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc, hc]
  simp only [← Category.assoc] at hu ⊢
  rw [hu]
  simp only [Category.assoc]
  rw [constantAssociatedExtendScalarsComparison_unit_map_sectionEvaluation_assoc φ Y M a q, hn]

end Langlands.Shimura.Coefficients
