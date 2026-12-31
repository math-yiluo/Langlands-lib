import Langlands.Representation.CuspidalInduction.FrameDirection

/-! The two strict groups at each sample and the transverse
factorization. A step within one cell needs no wall. -/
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

namespace Frame
open CutSpace
variable {L : List ℝ≥0} (C : Frame D L) {d : TranslationSpace D.i}
    (W : Walk (cuts D L) C.a d) (hz : 0 ∈ L)

def coord (i : ℕ) := ray (P := D) W.a d (W.time i)

theorem coord_in (i : ℕ) : C.coord W i ∈ C.plane := by
  change C.coord W i ∈ affineSpan ℝ (facet (cuts D L) C.a)
  rw [← W.full i]
  exact subset_affineSpan ℝ _ (mem_facet_self _ _)

theorem span_eq (i : ℕ) :
    vectorSpan ℝ (facet (cuts D L) (C.coord W i)) = C.plane.direction := by
  rw [← direction_affineSpan]
  exact congrArg AffineSubspace.direction (W.full i)

theorem normal_dir (i : ℕ) : W.normal i ∈ C.plane.direction := by
  rw [plane,direction_affineSpan]
  exact W.tangent _

include hz in
theorem next_step (i : ℕ) :
    Slice.Step (Z h) 0 (W.normal i) (C.coord W i) (C.coord W (i+1)) := by
  rcases W.step i with same|⟨p,ac⟩
  · have eq : (Z h).moyPrasadPlus (C.coord W i) 0 =
        (Z h).moyPrasadPlus (C.coord W (i+1)) 0 := (apartment_const (Z h) hz same).2
    constructor <;> rw [eq]
  have wy : W.normal i ∈ vectorSpan ℝ (facet (cuts D L) (C.coord W i)) := by
    rw [C.span_eq]; exact C.normal_dir W i
  have wz : W.normal i ∈ vectorSpan ℝ (facet (cuts D L) (C.coord W (i+1))) := by
    rw [C.span_eq]; exact C.normal_dir W i
  exact (panelOf h hz ac wy wz).step h.data

include hz in
theorem initial_group {p : D.ReducedBuilding} (hp : p ∈ C.region) :
    strict h (C.chartAt (C.coord W 0)) 0 = strict h p 0 := by
  have a : C.chartAt (C.coord W 0) ∈ C.region := by
    rw [C.coordinates h hz,coord,ray,W.start,zero_smul,zero_vadd]
    exact Set.mem_image_of_mem _ W.initial
  have k := cell_const h hz hp
  exact (cell_const h hz a).2.trans k.2.symm

end Frame

end CuspidalInduction.RootMotion.Actual
