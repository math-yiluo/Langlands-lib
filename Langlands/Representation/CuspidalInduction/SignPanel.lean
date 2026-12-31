import Langlands.Representation.CuspidalInduction.Walk
import Langlands.Representation.CuspidalInduction.TripExit
import Langlands.Representation.CuspidalInduction.AxisStages

/-! Construct both closed carriers and the common panel in the
translation space based at the wall point. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional
open Langlands.GroupScheme.RealTorusSpace

open scoped RealInnerProductSpace
open CutSpace
variable {L : List ℝ≥0} {x y z : D.Apartment} {w : TranslationSpace D.i}

variable (hz : 0 ∈ L) (ac : CutSpace.Across (cuts D L) y z w x)
    (wy : w ∈ vectorSpan ℝ (facet (cuts D L) y)) (wz : w ∈ vectorSpan ℝ (facet (cuts D L) z))

def panelOf (hz : 0 ∈ L) (ac : CutSpace.Across (cuts D L) y z w x)
    (wy : w ∈ vectorSpan ℝ (facet (cuts D L) y)) (wz : w ∈ vectorSpan ℝ (facet (cuts D L) z)) :
    Slice.Panel D y z w where
  x := x
  S := foot (cuts D L) x x
  H := foot (cuts D L) x y
  H' := foot (cuts D L) x z
  wall := foot_face ac.left
  wall' := foot_face ac.right
  hx := foot_zero (mem_facetClosure_self _ _)
  near := fun _ ha f hf => ha f (zero_subset hz hf)
  inside := fun _ ha f hf => ha f (zero_subset hz hf)
  inside' := fun _ ha f hf => ha f (zero_subset hz hf)
  dir := by rw [foot_span (cut_near h _ _) ac.left]; exact wy
  dir' := by rw [foot_span (cut_near h _ _) ac.right]; exact wz
  back := by
    rw [foot_span (cut_near h _ _) (mem_facetClosure_self _ _)]
    exact ac.back
  forth := by
    rw [foot_span (cut_near h _ _) (mem_facetClosure_self _ _)]
    exact ac.forth

theorem panel_tests :
    let H := panelOf h hz ac wy wz
    (Module.finrank ℝ (vectorSpan ℝ H.S) + 1 = Module.finrank ℝ (vectorSpan ℝ H.H)) ∧
      y -ᵥ H.x ∈ H.H ∧ (∀ a ∈ H.S, ⟪w,a⟫ = 0) := by
  dsimp only [panelOf]
  rw [foot_span (cut_near h _ _) ac.left,foot_span (cut_near h _ _) (mem_facetClosure_self _ _)]
  refine ⟨ac.dim,foot_top _ _ _,fun a ha => ac.orth a ?_⟩
  have c := closed_plane (cut_near h L x)
    (show a +ᵥ x ∈ facetClosure (cuts D L) x from ha)
  have v := AffineSubspace.vsub_mem_direction c
    (subset_affineSpan ℝ _ (mem_facet_self _ _))
  rwa [direction_affineSpan,vadd_vsub] at v

end CuspidalInduction.RootMotion.Actual
