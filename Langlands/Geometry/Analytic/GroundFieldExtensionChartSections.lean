import Langlands.Geometry.Analytic.AtlasChartSections
import Langlands.Geometry.Analytic.CompatibleLocalizedGroundFieldExtension

/-! # Scalar extension of chart section families -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.CompleteUltrametricField

open CompatibleAtlasPresentation
open IndexedAffinoidAtlas.ChartSections
open AffinoidAtlasPresentation.GroundFieldExtension (admissible_iff)
open AffinoidAtlasPresentation.GroundFieldExtension.CompleteField
  (compatibleExtend compatibleExtendId compatibleExtendComp)
open IndexedAffinoidAtlas.GroundFieldExtension
  (range_chart_subset_iff projection_image_chart unitCompatibleMap_pullback_same
    towerAdmissible_iff towerCompatibleHom_pullback_same)
open PresentedAffinoidAlgebra.GroundFieldExtension (iota map_iota unitEquiv_apply towerEquiv_iota)

variable {K L M : CompleteUltrametricField.{u}}

/-- Send each original chart element to its structural image in the
scalar-extended chart algebra. -/
def extendChartSections (e : K ⟶ L) (A : K.CompatibleCategory.{u, v}) :
    A.presentation.atlas.ChartSections →+*
      ((compatibleExtend.{u, v} e).obj A).presentation.atlas.ChartSections := by
  letI := e.normedAlgebra
  let a := A.presentation.atlas
  refine {
    toFun := fun s => ⟨fun i => iota K L (a.algebra i) (eval (a := a) i s), ?_⟩
    map_zero' := IndexedAffinoidAtlas.ChartSections.ext fun i =>
      map_zero (iota K L (a.algebra i)).toAlgHom
    map_one' := IndexedAffinoidAtlas.ChartSections.ext fun i =>
      map_one (iota K L (a.algebra i)).toAlgHom
    map_add' := fun _ _ => IndexedAffinoidAtlas.ChartSections.ext fun i =>
      map_add (iota K L (a.algebra i)).toAlgHom _ _
    map_mul' := fun _ _ => IndexedAffinoidAtlas.ChartSections.ext fun i =>
      map_mul (iota K L (a.algebra i)).toAlgHom _ _ }
  intro i j h
  let h' := (range_chart_subset_iff K L a i j).mp h
  change PresentedAffinoidAlgebra.GroundFieldExtension.map K L (a.restriction i j h')
    (iota K L (a.algebra j) (eval (a := a) j s)) = iota K L (a.algebra i) (eval (a := a) i s)
  rw [map_iota, s.restriction_eval i j h']

/-- The extended section evaluated on a retained chart is the original
chart value sent through the structural map. -/
theorem eval_extendChartSections (e : K ⟶ L) (A : K.CompatibleCategory.{u, v})
    (i : A.presentation.atlas.Index) (s : A.presentation.atlas.ChartSections) :
    let := e.normedAlgebra
    eval (a := ((compatibleExtend.{u, v} e).obj A).presentation.atlas) i
      (extendChartSections.{u, v} e A s) =
        iota K L (A.presentation.atlas.algebra i) (eval (a := A.presentation.atlas) i s) :=
  rfl

set_option maxHeartbeats 600000 in
/-- Scalar extension of sections commutes with every strong pullback. -/
theorem extendChartSections_naturality (e : K ⟶ L) {A B : K.CompatibleCategory.{u, v}}
    (f : A ⟶ B) :
    (chartSectionPullback (A := (compatibleExtend.{u, v} e).obj A)
        (B := (compatibleExtend.{u, v} e).obj B) ((compatibleExtend.{u, v} e).map f)).toRingHom.comp
        (extendChartSections.{u, v} e B) =
      (extendChartSections.{u, v} e A).comp (chartSectionPullback f).toRingHom := by
  let := e.normedAlgebra
  let F := (compatibleExtend.{u, v} e).map f
  apply RingHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  obtain ⟨j, hj⟩ := f.target_exists i
  have hF := (admissible_iff K L f.toStrongHom f.compatible i j).mpr hj
  change eval i (chartSectionPullback F (extendChartSections.{u, v} e B s)) =
    iota K L (A.presentation.atlas.algebra i)
      (eval (a := A.presentation.atlas) i (chartSectionPullback f s))
  rw [eval_chartSectionPullback F (extendChartSections.{u, v} e B s) i j hF,
    eval_chartSectionPullback f s i j hj]
  exact map_iota (L := L) (f.pullback i j hj) (eval j s)

/-- At the identity field map, section extension is pullback by the
original analytic unit comparison. -/
theorem extendChartSections_id (A : K.CompatibleCategory.{u, v}) :
    extendChartSections.{u, v} (𝟙 K) A =
      (chartSectionPullback (A := (compatibleExtend.{u, v} (𝟙 K)).obj A) (B := A)
        ((compatibleExtendId.{u, v} K).app A)).toRingHom := by
  let : NormedAlgebra K K := (𝟙 K : K ⟶ K).normedAlgebra
  let f : (compatibleExtend.{u, v} (𝟙 K)).obj A ⟶ A := (compatibleExtendId.{u, v} K).app A
  let a := A.presentation.atlas
  apply RingHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  have hi : f.baseMap '' range (((compatibleExtend.{u, v} (𝟙 K)).obj A).presentation.atlas.chart i) ⊆
      range (a.chart i) :=
    (projection_image_chart K K a i).le
  change iota K K (a.algebra i) (eval (a := a) i s) = eval i (chartSectionPullback f s)
  rw [eval_chartSectionPullback f s i i hi]
  have h := unitCompatibleMap_pullback_same K A.presentation i hi
  change f.pullback i i hi = _ at h
  rw [h]
  exact (unitEquiv_apply K (a.algebra i) (eval (a := a) i s)).symm

set_option maxHeartbeats 400000 in
private theorem eval_extendChartSections_comp (d : K ⟶ L) (e : L ⟶ M)
    (A : K.CompatibleCategory.{u, v}) (i : A.presentation.atlas.Index)
    (s : A.presentation.atlas.ChartSections) :
    let B := (compatibleExtend.{u, v} d).obj A
    let S := (compatibleExtend.{u, v} e).obj B
    let D := (compatibleExtend.{u, v} (d ≫ e)).obj A
    let f : D ⟶ S := (compatibleExtendComp.{u, v} d e).hom.app A
    let t := extendChartSections.{u, v} e B (extendChartSections.{u, v} d A s)
    eval (a := D.presentation.atlas) i (chartSectionPullback f t) =
      eval (a := D.presentation.atlas) i (extendChartSections.{u, v} (d ≫ e) A s) := by
  dsimp only
  let := d.normedAlgebra
  let := e.normedAlgebra
  let := (d ≫ e).normedAlgebra
  let : IsScalarTower K L M := d.isScalarTower_comp e
  let D := (compatibleExtend.{u, v} (d ≫ e)).obj A
  let B := (compatibleExtend.{u, v} d).obj A
  let S := (compatibleExtend.{u, v} e).obj B
  let f : D ⟶ S := (compatibleExtendComp.{u, v} d e).hom.app A
  let a := A.presentation.atlas
  let t := extendChartSections.{u, v} e B (extendChartSections.{u, v} d A s)
  let y := eval (a := B.presentation.atlas) i (extendChartSections.{u, v} d A s)
  let x := eval (a := a) i s
  have hi : f.baseMap '' range (D.presentation.atlas.chart i) ⊆ range (S.presentation.atlas.chart i) :=
    (towerAdmissible_iff K L M a i i).mpr Subset.rfl
  have h := towerCompatibleHom_pullback_same K L M a i hi
  change f.pullback i i hi = _ at h
  change eval (a := D.presentation.atlas) i (chartSectionPullback f t) =
    eval (a := D.presentation.atlas) i (extendChartSections.{u, v} (d ≫ e) A s)
  calc
    _ = f.pullback i i hi (eval (a := S.presentation.atlas) i t) :=
      eval_chartSectionPullback f t i i hi
    _ = f.pullback i i hi
        (iota L M (B.presentation.atlas.algebra i) (iota K L (a.algebra i) x)) :=
      congrArg (f.pullback i i hi) ((eval_extendChartSections.{u, v} e B i _).trans
        (congrArg (iota L M (B.presentation.atlas.algebra i))
          (show y = iota K L (a.algebra i) x from eval_extendChartSections.{u, v} d A i s)))
    _ = iota K M (a.algebra i) x := (congrArg (fun p : BoundedAlgHom M
        (S.presentation.atlas.algebra i) (D.presentation.atlas.algebra i) =>
          p (iota L M (B.presentation.atlas.algebra i) (iota K L (a.algebra i) x))) h).trans
        (towerEquiv_iota K L M (a.algebra i) x)
    _ = _ := (eval_extendChartSections.{u, v} (d ≫ e) A i s).symm

/-- Direct extension of sections is successive extension followed by the
full pullback of the analytic tower comparison. -/
theorem extendChartSections_comp (d : K ⟶ L) (e : L ⟶ M) (A : K.CompatibleCategory.{u, v}) :
    (chartSectionPullback (A := (compatibleExtend.{u, v} (d ≫ e)).obj A)
        (B := (compatibleExtend.{u, v} e).obj ((compatibleExtend.{u, v} d).obj A))
        ((compatibleExtendComp.{u, v} d e).hom.app A)).toRingHom.comp
        ((extendChartSections.{u, v} e ((compatibleExtend.{u, v} d).obj A)).comp
          (extendChartSections.{u, v} d A)) =
      extendChartSections.{u, v} (d ≫ e) A :=
  RingHom.ext fun s => IndexedAffinoidAtlas.ChartSections.ext fun i =>
    eval_extendChartSections_comp.{u, v} d e A i s

end Langlands.Analytic.CompleteUltrametricField
