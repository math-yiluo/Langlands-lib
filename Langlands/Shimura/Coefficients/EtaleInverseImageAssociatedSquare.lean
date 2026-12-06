import Langlands.Shimura.Coefficients.EtaleInverseImageAssociatedCoherence
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # Associated coefficient comparison in a square of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {X Z X' Z' : Scheme.{u}} {p : X' ⟶ X} {q : Z' ⟶ Z} {f : Z ⟶ X} {g : Z' ⟶ X'}
  (s : q ≫ f = g ≫ p) {G : Type u} [Group G] (Y : Action X.Etale G)

set_option hygiene false in
local notation "B(" f "," Y ")" => (etaleTorsorPullbackFunctor f G).obj Y
set_option hygiene false in
local notation "cF" => (etaleTorsorPullbackComp f G q).app Y
set_option hygiene false in
local notation "cG" => (etaleTorsorPullbackComp p G g).app Y
set_option hygiene false in
local notation "cE" => eqToIso (congrArg (fun k : Z' ⟶ X => B(k,Y)) s)

/-- The two iterated pullbacks of an étale cover along a commuting square
are identified through the pullback along the common composite. -/
def etaleTorsorPullbackSquareIso : B(q,B(f,Y)) ≅ B(g,B(p,Y)) :=
  (cF).symm ≪≫ cE ≪≫ cG

variable (R : Type u) [CommRing R] (M : Action (ModuleCat.{u} R) G)

set_option hygiene false in
local notation "I(" f ")" => inverseImage f R
set_option hygiene false in
local notation "A" => (etaleAssociatedFunctor X Y).obj M
set_option hygiene false in
local notation "κ(" f "," Y ")" => (inverseImageConstantAssociatedMap f R Y).app M
set_option hygiene false in
local notation "sQ" => squareInverseImageMap R p q f g s A

/-- The inverse-image comparison across a square, expressed in the
associated coefficient sheaves of the two iterated covers. -/
@[reassoc]
theorem inverseImageConstantAssociatedMap_square :
    sQ ≫ (I(q)).map κ(f,Y) ≫ κ(q,B(f,Y)) =
      (I(g)).map κ(p,Y) ≫ κ(g,B(p,Y)) ≫
        (etaleAssociatedCoverIso R M (etaleTorsorPullbackSquareIso s Y)).hom := by
  let e := (inverseImageComp R f q).hom.app A
  let e' := (inverseImageComp R p g).hom.app A
  let t := (inverseImageCongr R s).inv.app A
  let C := (etaleAssociatedCoverIso R M cF).hom
  have hF : e ≫ κ(q ≫ f,Y) = (I(q)).map κ(f,Y) ≫ κ(q,B(f,Y)) ≫ C :=
    inverseImageConstantAssociatedMap_comp f R Y M q
  have hG : e' ≫ κ(g ≫ p,Y) = (I(g)).map κ(p,Y) ≫ κ(g,B(p,Y)) ≫
      (etaleAssociatedCoverIso R M cG).hom :=
    inverseImageConstantAssociatedMap_comp p R Y M g
  have hE : t ≫ κ(q ≫ f,Y) = κ(g ≫ p,Y) ≫ (etaleAssociatedCoverIso R M cE).hom := by
    rw [show t = (inverseImageCongr R s.symm).hom.app A from inverseImageCongr_inv_app R s A,
      inverseImageConstantAssociatedMap_congr]
    have he : (eqToIso (congrArg (fun k : Z' ⟶ X => B(k,Y)) s.symm)).symm = cE := by
      apply Iso.ext
      simp
    rw [he]
  have hs : sQ ≫ e = e' ≫ t := by
    simp only [squareInverseImageMap, projectionInverseImageIso, Iso.trans_hom, Iso.trans_inv,
      NatTrans.comp_app, inverseImageCongr_refl, Iso.refl_hom, Category.comp_id,
      Category.assoc, Iso.inv_hom_id_app, e, e', t]
  have hC : (etaleAssociatedCoverIso R M (etaleTorsorPullbackSquareIso s Y)).hom ≫ C =
      (etaleAssociatedCoverIso R M cG).hom ≫ (etaleAssociatedCoverIso R M cE).hom := by
    dsimp only [C]
    rw [etaleAssociatedCoverIso_hom_comp, etaleAssociatedCoverIso_hom_comp]
    congr 2
    apply Iso.ext
    simp [etaleTorsorPullbackSquareIso, Iso.trans_hom]
  apply (cancel_mono C).mp
  simp only [Category.assoc]
  rw [← hF, ← Category.assoc sQ e, hs, Category.assoc, hE,
    ← Category.assoc e', hG, Category.assoc, Category.assoc, hC]

end Langlands.Shimura.Coefficients
