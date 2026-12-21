import Langlands.Ngo.Endoscopy.GroupTwist
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Character transport in the chart of a twisted group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo
open scoped CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {X S : Scheme.{u}} {Δ : Type v} [Group Δ] {P : EtaleRightTorsor X Δ}
    {Y : GroupScheme X} {φ : Δ →* Aut Y} (B : TwistedGroup P φ)
    (b : S ⟶ X) (a : S ⟶ S) (ha : a ≫ b = b) (q : P.F.obj (op (Over.mk b)))
    (d : Δ) (hq : P.F.map (Over.homMk a ha : Over.mk b ⟶ Over.mk b).op q =
      P.act q (LocallyConstant.const _ d))

private theorem chart_point (T : Over S) (y : T ⟶ ((GroupScheme.baseChange b).obj Y).X) :
    baseChangePointsEquiv b B.bundle T (y ≫ (B.chartIso q).hom.hom.hom) =
      B.chart (P.F.map (Over.homMk T.hom rfl : (Over.map b).obj T ⟶ Over.mk b).op q)
        (baseChangePointsEquiv b Y T y) := by
  exact (congrArg (baseChangePointsEquiv b B.bundle T) (B.chartIso_apply q y)).trans
    ((baseChangePointsEquiv b B.bundle T).apply_symm_apply _)

include hq in
private theorem descentPoint_chart (T : Over S) (y : T ⟶ ((GroupScheme.baseChange b).obj Y).X) :
    descentPoint b a ha B.bundle T ((y ≫ ((GroupScheme.baseChange b).map
      (φ d).asIso.hom).hom.hom) ≫ (B.chartIso q).hom.hom.hom) =
      descentPoint b a ha Y T y ≫ (B.chartIso q).hom.hom.hom := by
  let p (V : Over S) : (Over.map b).obj V ⟶ Over.mk b := Over.homMk V.hom rfl
  let h : Over.mk b ⟶ Over.mk b := Over.homMk a ha
  let i := (descentTestIso b a ha T).inv
  let T' := (Over.map a).obj T
  have eh : p T' = i ≫ p T ≫ h := by
    ext1
    change T.hom ≫ a = 𝟙 _ ≫ T.hom ≫ a
    rw [Category.id_comp]
  have eq : P.F.map (p T').op q =
      P.act (P.F.map i.op (P.F.map (p T).op q)) (LocallyConstant.const _ d) := by
    rw [eh, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      show P.F.map h.op q = _ from hq, P.restrict_act, P.restrict_act]
    rfl
  apply (baseChangePointsEquiv b B.bundle T').injective
  rw [baseChangePointsEquiv_descentPoint, chart_point, chart_point,
    baseChangePointsEquiv_descentPoint, baseChangePointsEquiv_comp]
  let x := baseChangePointsEquiv b Y T y
  change i ≫ B.chart (P.F.map (p T).op q) (x ≫ (φ d).asIso.hom.hom.hom) =
    B.chart (P.F.map (p T').op q) (i ≫ x)
  rw [eq, B.changeFrame, ← B.naturality, Category.assoc]

include hq in
/-- A change of frame by `d` contributes precomposition by the inverse action of `d`
to character transport in the chart. -/
theorem transportCharacter_chart (χ : (GroupScheme.baseChange b).obj Y ⟶ (Gm S).toGrp) :
    transportCharacter b a ha B.bundle ((B.chartIso q).inv ≫ χ) =
      (B.chartIso q).inv ≫ (GroupScheme.baseChange b).map (φ d).asIso.inv ≫
        transportCharacter b a ha Y χ := by
  let A := (GroupScheme.baseChange b).mapIso (φ d).asIso
  let C : (GroupScheme.baseChange b).obj Y ≅ (GroupScheme.baseChange b).obj B.bundle :=
    B.chartIso q
  change transportCharacter b a ha B.bundle (C.inv ≫ χ) = C.inv ≫ A.inv ≫ _
  apply (cancel_epi C.hom).mp
  apply (cancel_epi A.hom).mp
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  apply hom_ext_points
  intro T y
  apply (Gm.pointsEquiv S T).injective
  let z := (y ≫ A.hom.hom.hom) ≫ C.hom.hom.hom
  have e : descentPoint b a ha B.bundle T z = descentPoint b a ha Y T y ≫ C.hom.hom.hom :=
    descentPoint_chart B b a ha q d hq T y
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  refine (transportCharacter_points b a ha B.bundle (C.inv ≫ χ) T z).trans ?_
  rw [e, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
  exact (transportCharacter_points b a ha Y χ T y).symm

end Langlands.Endoscopy.Weighted.LocalModel
