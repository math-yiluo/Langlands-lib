import Langlands.Endoscopy.Weighted.DiscPunctureLoop
import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.Ngo.Counting.SpringerCosetsProof

/-! # Comparing disc models over two presentations of the same arc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscLoop

/-- Projection of the puncture loop back to the group on the curve. -/
theorem punctureLoop_fst {k : CommRingCat.{u}} {Y : Scheme.{u}} (J : GroupScheme Y)
    (d : Spec (CommRingCat.of (PowerSeries k)) ⟶ Y) (a : arcPuncture (k := k) d ⟶ J.X) :
    (punctureLoop (k := k) J d a).left ≫ pullback.fst J.X.hom d = a.left := by
  let i := DiscLoop.inclusion (selfTest k) d
  let e := Descent.pullbackComparison d (discSpec (selfTest k)).hom d (selfTest_comp d) J
  change (sectionsEquiv _ (puncture (selfTest k)) ((sectionsEquiv J i).symm a ≫
    e.inv.hom.hom)).left ≫ _ = _
  rw [sectionsEquiv_left, Over.comp_left, Category.assoc, Category.assoc,
    Descent.pullbackComparison_inv_fst]
  exact sectionsEquiv_symm_fst J i a

open private Langlands.Ngo.Counting.referenceLoop_comp from
  Langlands.Ngo.Counting.SpringerCosetsProof

/-- Evaluation of a centralizer loop is postcomposition with its disc homomorphism. -/
theorem referenceLoop_eq_comp {k : CommRingCat.{u}}
    {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D : SpringerDatum G}
    {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
    (F : D.CentralizerFamily J χ) (A : CommAlgCat.{u} k) (j : (loop J).obj A) :
    F.referenceLoop A j = j ≫ F.hom.hom.hom := by
  exact Langlands.Ngo.Counting.referenceLoop_comp F A j

end Langlands.Ngo.Hitchin.DiscProduct

namespace Langlands.Endoscopy.Weighted.CurveFrame
open Langlands.GroupScheme.Descent

variable {S Y Z U V : Scheme.{u}} (b : Y ⟶ S) (f : Z ⟶ Y)
  (c : U ⟶ S) (d : V ⟶ Z) (r : V ⟶ U) (h : r ≫ c = (d ≫ f) ≫ b)
  {H : GroupScheme S} {J : GroupScheme Z}
  (e : (baseChange f).obj ((baseChange b).obj H) ≅ J)

/-- The identification over a common disc induced by the two paths to the base. -/
def discModel : (baseChange r).obj ((baseChange c).obj H) ≅ (baseChange d).obj J :=
  pullbackComparison c r _ h H ≪≫ (pullbackComparison b (d ≫ f) _ rfl H).symm ≪≫
    (pullbackComparison f d _ rfl ((baseChange b).obj H)).symm ≪≫ (baseChange d).mapIso e

/-- View a point on the new disc as a point of the original disc group. -/
def readDisc (W : Over V) : (W ⟶ ((baseChange d).obj J).X) ≃*
    ((Over.map r).obj W ⟶ ((baseChange c).obj H).X) :=
  (isoPointsEquiv (discModel b f c d r h e).symm W).trans
    (baseChangePointsEquiv r ((baseChange c).obj H) W)

theorem readDisc_fst {W : Over V} (a : W ⟶ ((baseChange d).obj J).X) :
    (readDisc b f c d r h e W a).left ≫ pullback.fst H.X.hom c =
      a.left ≫ pullback.fst J.X.hom d ≫ e.inv.hom.hom.left ≫
        pullback.fst ((baseChange b).obj H).X.hom f ≫ pullback.fst H.X.hom b := by
  have hm : ((baseChange d).map e.inv).hom.hom.left ≫
      pullback.fst ((baseChange f).obj ((baseChange b).obj H)).X.hom d =
      pullback.fst J.X.hom d ≫ e.inv.hom.hom.left := pullback.lift_fst _ _ _
  change ((a.left ≫ ((baseChange d).map e.inv).hom.hom.left ≫
    (pullbackComparison f d _ rfl ((baseChange b).obj H)).hom.hom.hom.left ≫
    (pullbackComparison b (d ≫ f) _ rfl H).hom.hom.hom.left ≫
    (pullbackComparison c r _ h H).inv.hom.hom.left) ≫
    pullback.fst ((baseChange c).obj H).X.hom r) ≫ pullback.fst H.X.hom c = _
  simp only [Category.assoc, pullbackComparison_inv_fst, pullbackComparison_hom_fst]
  rw [pullbackComparison_hom_fst_assoc,
    ← Category.assoc ((baseChange d).map e.inv).hom.hom.left, hm, Category.assoc]

variable {H' : GroupScheme S} {J' : GroupScheme Z}
  (e' : (baseChange f).obj ((baseChange b).obj H') ≅ J')
  (j : (baseChange c).obj H ⟶ (baseChange c).obj H')
  (v : (baseChange d).obj J ⟶ (baseChange d).obj J')
  (hc : (baseChange r).map j ≫ (discModel b f c d r h e').hom =
    (discModel b f c d r h e).hom ≫ v)

include hc in
theorem readDisc_map {W : Over V} (a : W ⟶ ((baseChange d).obj J).X) :
    readDisc b f c d r h e' W (a ≫ v.hom.hom) =
      readDisc b f c d r h e W a ≫ j.hom.hom := by
  have hi : v ≫ (discModel b f c d r h e').inv =
      (discModel b f c d r h e).inv ≫ (baseChange r).map j := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold readDisc
  simp only [MulEquiv.trans_apply, isoPointsEquiv_apply, Iso.symm_hom]
  rw [← baseChangePointsEquiv_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => a ≫ t.hom.hom) hi |> congrArg (baseChangePointsEquiv r _ W)

end Langlands.Endoscopy.Weighted.CurveFrame
