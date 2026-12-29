import Langlands.Ngo.Hitchin.CameralDiscChart
import Langlands.Ngo.Hitchin.LineTwistChart

/-! # Group schemes in a line frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.GroupDilation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {Y : Scheme.{u}} {C : Over Y} {J : GroupScheme C.left} {δ : Dilation C}
  {σ : Dilation ((Over.map C.hom).obj J.X)} (h : GroupDilation J δ σ) {D : LineBundle Y}
  (L : LineTwist σ D) (Q : LineTwist δ D) (Z : Over Q.bundle.left)
  (e : LineFrame D ((Over.map Q.bundle.hom).obj Z))

local notation "m" => Over.map Q.bundle.hom

private theorem proj_chart (T : Over Z.left) :
    (Q.chart (e.restrict ((m).map (testProjection Z T)))
      (𝟙 _ ≫ basePoint ((Over.map Z.hom).obj T))).left = T.hom ≫ (Q.chart e (𝟙 _ ≫ basePoint Z)).left := by
  have hc := Q.chart_natural e ((m).map (testProjection Z T)) (𝟙 _ ≫ basePoint Z)
  rw [Category.id_comp, map_basePoint] at hc
  rw [Category.id_comp, Category.id_comp]
  exact congrArg Over.Hom.left hc.symm

private def readPoint (T : Over Z.left) :
    (T ⟶ ((baseChange Z.hom).obj (h.group L Q)).X) ≃*
      (T ⟶ ((baseChange (Q.chart e (𝟙 _ ≫ basePoint Z)).left).obj J).X) :=
  (((baseChangePointsEquiv Z.hom (h.group L Q) T).trans
    (h.coordEquiv L Q _ (e.restrict ((m).map (testProjection Z T))))).trans
    (reindexPoints (proj_chart Q Z e T))).trans
    (baseChangePointsEquiv (Q.chart e (𝟙 _ ≫ basePoint Z)).left J T).symm

private theorem readPoint_left (T : Over Z.left)
    (x : T ⟶ ((baseChange Z.hom).obj (h.group L Q)).X) :
    (baseChangePointsEquiv (Q.chart e (𝟙 _ ≫ basePoint Z)).left J T (h.readPoint L Q Z e T x)).left =
      (L.chart (e.restrict ((m).map (testProjection Z T)))
        (h.total L Q _ (baseChangePointsEquiv Z.hom (h.group L Q) T x))).left := by
  refine (congrArg Over.Hom.left (MulEquiv.apply_symm_apply
    (baseChangePointsEquiv (Q.chart e (𝟙 _ ≫ basePoint Z)).left J T) _)).trans ?_
  exact (reindexPoints_left (proj_chart Q Z e T)
    (h.coordEquiv L Q _ (e.restrict ((m).map (testProjection Z T)))
      (baseChangePointsEquiv Z.hom (h.group L Q) T x))).trans
    (h.coordEquiv_left L Q _ _ _)

private theorem readPoint_natural {T T' : Over Z.left} (f : T' ⟶ T)
    (x : T ⟶ ((baseChange Z.hom).obj (h.group L Q)).X) :
    h.readPoint L Q Z e T' (f ≫ x) = f ≫ h.readPoint L Q Z e T x := by
  let i := (Over.map Z.hom).map f
  let j := (m).map i
  have hj : j ≫ (m).map (testProjection Z T) = (m).map (testProjection Z T') := by
    rw [← Functor.map_comp, testProjection_natural]
  have he : e.restrict ((m).map (testProjection Z T')) =
      (e.restrict ((m).map (testProjection Z T))).restrict j := by
    rw [LineFrame.restrict_comp, hj]
  let y := baseChangePointsEquiv Z.hom (h.group L Q) T x
  have hy : h.total L Q _ (i ≫ y) = j ≫ h.total L Q _ y := Over.OverMorphism.ext rfl
  apply (baseChangePointsEquiv (Q.chart e (𝟙 _ ≫ basePoint Z)).left J T').injective
  apply Over.OverMorphism.ext
  rw [readPoint_left, baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality,
    Over.comp_left, readPoint_left, he, hy, ← L.chart_natural]
  rfl

/-- The line frame identifies the pullback of the twisted group with the
pullback of the original group at the chart coordinate. -/
def lineGroupIso :
    (baseChange Z.hom).obj (h.group L Q) ≅ (baseChange (Q.chart e (𝟙 _ ≫ basePoint Z)).left).obj J :=
  isoOfPoints (h.readPoint L Q Z e) (h.readPoint_natural L Q Z e)

/-- On sections over the base, the isomorphism is the coordinate map in the given frame. -/
theorem lineGroupIso_section (x : Over.mk (𝟙 Z.left) ⟶ ((baseChange Z.hom).obj (h.group L Q)).X) :
    baseChangeBasePointsEquiv (Q.chart e (𝟙 _ ≫ basePoint Z)).left J (x ≫ (h.lineGroupIso L Q Z e).hom.hom.hom) =
      h.coord L Q Z (𝟙 _) e (baseChangeBasePointsEquiv Z.hom (h.group L Q) x) := by
  let T := Over.mk (𝟙 Z.left)
  let i : (Over.map Z.hom).obj T ⟶ Z := testProjection Z T
  let y := baseChangeBasePointsEquiv Z.hom (h.group L Q) x
  have hy : baseChangePointsEquiv Z.hom (h.group L Q) T x = i ≫ y := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show i.left = 𝟙 _ from rfl, Category.id_comp]
    exact (baseChangeBasePointsEquiv_left Z.hom (h.group L Q) x).symm
  have ht : h.total L Q _ (i ≫ y) = (m).map i ≫ h.total L Q _ y := Over.OverMorphism.ext rfl
  apply Over.OverMorphism.ext
  rw [lineGroupIso, comp_isoOfPoints_hom (h.readPoint L Q Z e)
    (h.readPoint_natural L Q Z e) T x, baseChangeBasePointsEquiv_left, coord_total]
  refine (h.readPoint_left L Q Z e T x).trans ?_
  rw [hy, ht, ← L.chart_natural, Over.comp_left]
  exact Category.id_comp _

end Langlands.Ngo.Hitchin.GroupDilation
