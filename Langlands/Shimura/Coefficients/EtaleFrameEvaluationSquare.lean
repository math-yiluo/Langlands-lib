import Langlands.Geometry.EtaleInverseImageSquareLaws
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationComposition

/-! # Evaluation in compatible frames over a commutative square -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {R : Type u} [CommRing R] {G : Type u} [Group G]
variable {X Z : Scheme.{u}} (f : Z ⟶ X)
variable (Y : Action X.Etale G) (M : Action (ModuleCat.{u} R) G)

local notation "Mod" => ModuleCat.{u} R
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Mod
local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "Yf" => (etaleTorsorPullbackFunctor f G).obj Y

private theorem frameEvaluation_precomp_aux {Q B : Z.Etale} (a : Q ⟶ B) (t : B ⟶ (Yf).V) :
    ((etaleAssociatedFunctor Z Yf).obj M).obj.map a.op ≫
        etaleAssociatedSectionEvaluation Yf M Q (a ≫ t) =
      etaleAssociatedSectionEvaluation Yf M B t ≫ ((Const Z).obj M.V).obj.map a.op := by
  have hn := (etaleAssociatedInclusion Z Yf M).hom.naturality a.op
  let F := (Const Z).obj M.V
  let e := (etaleAssociatedInclusion Z Yf M).hom
  change _ ≫ _ = _ ≫ F.obj.map (prod.map (𝟙 (Yf).V) a).op at hn
  change _ ≫ e.app (op Q) ≫ F.obj.map (prod.lift (a ≫ t) (𝟙 Q)).op =
    (e.app (op B) ≫ F.obj.map (prod.lift t (𝟙 B)).op) ≫ F.obj.map a.op
  rw [← Category.assoc, hn]
  simp only [Category.assoc, ← F.obj.map_comp, ← op_comp]
  apply congrArg (fun m : Q ⟶ (Yf).V ⨯ B => e.app (op B) ≫ F.obj.map m.op)
  apply prod.hom_ext <;> simp

/-- Restricting a section to a chart evaluates it in the restricted lift. -/
@[reassoc]
theorem inverseImageAssociatedSectionEvaluation_precomp {Q B : Z.Etale}
    (a : Q ⟶ B) (t : B ⟶ (Yf).V) :
    ((inverseImage f R).obj A).obj.map a.op ≫
        inverseImageAssociatedSectionEvaluation f Y M (a ≫ t) =
      inverseImageAssociatedSectionEvaluation f Y M t ≫ ((Const Z).obj M.V).obj.map a.op := by
  have hn := ((inverseImageConstantAssociatedMap f R Y).app M).hom.naturality a.op
  change ((inverseImage f R).obj A).obj.map a.op ≫ _ =
    _ ≫ ((etaleAssociatedFunctor Z Yf).obj M).obj.map a.op at hn
  unfold inverseImageAssociatedSectionEvaluation
  rw [← Category.assoc, hn, Category.assoc, frameEvaluation_precomp_aux, Category.assoc]

private theorem frameEvaluation_congr {f f' : Z ⟶ X} (h : f = f') {Q : Z.Etale}
    (t : Q ⟶ (etaleObjectPullback f).obj Y.V) (t' : Q ⟶ (etaleObjectPullback f').obj Y.V)
    (ht : t.left ≫ pullback.fst Y.V.hom f = t'.left ≫ pullback.fst Y.V.hom f') :
    ((inverseImageCongr R h).hom.app A).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation f' Y M t' =
      inverseImageAssociatedSectionEvaluation f Y M t := by
  subst f'
  have he : t = t' := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext ht
    exact (MorphismProperty.Over.w t).trans (MorphismProperty.Over.w t').symm
  subst t'
  rw [inverseImageCongr_refl R f]
  exact Category.id_comp _

variable {Z' : Scheme.{u}} (j : Z' ⟶ Z) [Etale j]

local notation "post" => EtalePullback.siteMap j

/-- View the given lift over the intermediate scheme as a lift of the chart
    into the cover pulled back along the composite. -/
def etaleFrameLiftAlongComposite {Q : Z'.Etale} (t : (post).obj Q ⟶ (Yf).V) :
    Q ⟶ (etaleObjectPullback (j ≫ f)).obj Y.V := by
  have hw : (t.left ≫ pullback.fst Y.V.hom f) ≫ Y.V.hom = Q.hom ≫ (j ≫ f) := by
    have hbase : t.left ≫ pullback.snd Y.V.hom f = Q.hom ≫ j := MorphismProperty.Over.w t
    rw [Category.assoc, pullback.condition, ← Category.assoc, hbase, Category.assoc]
  exact MorphismProperty.Over.homMk
    (pullback.lift (t.left ≫ pullback.fst Y.V.hom f) Q.hom hw) (pullback.lift_snd _ _ _)

theorem etaleFrameLiftAlongComposite_fst {Q : Z'.Etale} (t : (post).obj Q ⟶ (Yf).V) :
    (etaleFrameLiftAlongComposite f Y j t).left ≫ pullback.fst Y.V.hom (j ≫ f) =
      t.left ≫ pullback.fst Y.V.hom f :=
  pullback.lift_fst _ _ _

variable {X' : Scheme.{u}} (i : X' ⟶ X) (g : Z' ⟶ X') (h : g ≫ i = j ≫ f)

local notation "Yi" => (etaleTorsorPullbackFunctor i G).obj Y
local notation "If" => inverseImage f R
local notation "Ig" => inverseImage g R

/-- The two evaluations around a square agree when the lifts to the covering
    scheme have the same first coordinate. An étale vertical map on the chart
    side lets the input evaluation be computed on a chart of the original base. -/
@[reassoc]
theorem inverseImageAssociatedSectionEvaluation_square {Q : Z'.Etale}
    (t : (post).obj Q ⟶ (Yf).V) (s : Q ⟶ (etaleObjectPullback g).obj (Yi).V)
    (ht : s.left ≫ pullback.fst (Yi).V.hom g ≫ pullback.fst Y.V.hom i =
      t.left ≫ pullback.fst Y.V.hom f) :
    ((inverseImageSquare R i f g j h).hom.app A).hom.app (op Q) ≫
      ((inverseImageIsoRestriction j R).hom.app ((If).obj A)).hom.app (op Q) ≫
      inverseImageAssociatedSectionEvaluation f Y M t ≫
      ((EtalePullback.constantPullbackIso j Mod).hom.app M.V).hom.app (op Q) =
    ((Ig).map ((inverseImageConstantAssociatedMap i R Y).app M)).hom.app (op Q) ≫
      inverseImageAssociatedSectionEvaluation g (Yi) M s := by
  let b := s ≫ (etaleObjectPullbackComp i g).inv.app Y.V
  have hb : b ≫ etaleTorsorPullbackCompMap i g Y = s := by
    change (s ≫ (etaleObjectPullbackComp i g).inv.app Y.V) ≫
      (etaleObjectPullbackComp i g).hom.app Y.V = s
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id s
  have hp : b.left ≫ pullback.fst Y.V.hom (g ≫ i) = t.left ≫ pullback.fst Y.V.hom f := by
    have hb' := congrArg (fun x : Q ⟶ (etaleObjectPullback g).obj (Yi).V =>
      x.left ≫ pullback.fst (Yi).V.hom g ≫ pullback.fst Y.V.hom i) hb
    change (b.left ≫ ((etaleObjectPullbackComp i g).hom.app Y.V).left) ≫
        pullback.fst (pullback.snd Y.V.hom i) g ≫ pullback.fst Y.V.hom i = _ at hb'
    simp only [Category.assoc, etaleObjectPullbackComp_hom_fst_fst] at hb'
    exact hb'.trans ht
  let c := etaleFrameLiftAlongComposite f Y j t
  have hc : c.left ≫ pullback.fst Y.V.hom (j ≫ f) = t.left ≫ pullback.fst Y.V.hom f :=
    etaleFrameLiftAlongComposite_fst f Y j t
  rw [← hb, inverseImageAssociatedSectionEvaluation_comp_pullback,
    ← inverseImageAssociatedSectionEvaluation_comp_etale f j Y M c t hc, ← Category.assoc]
  have hsq : (inverseImageSquare R i f g j h).hom.app A ≫ (inverseImageComp R f j).hom.app A =
      (inverseImageComp R i g).hom.app A ≫ (inverseImageCongr R h).hom.app A := by
    simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hsq' := congrArg (fun x => x.hom.app (op Q)) hsq
  change (_ ≫ _) = (_ ≫ _) at hsq'
  rw [hsq', Category.assoc, frameEvaluation_congr Y M h b c (hp.trans hc.symm)]

end Langlands.Shimura.Coefficients
