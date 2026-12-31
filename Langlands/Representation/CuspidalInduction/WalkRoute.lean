import Langlands.Representation.CuspidalInduction.WalkGroups

/-! A route on the translated plane. Its positive radical exhausts
along the sampled sequence without a positive lower bound on the steps. -/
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

theorem exhaust_walk {m : rationalPoints G} (hm : m ∈ C.subgroup (positive D.i d)) :
    ∃ i, m ∈ strict h (C.chartAt (C.coord W i)) 0 := by
  have u := ((C.move (positive D.i d)).inv m).mp hm
  obtain ⟨i,hi⟩ := exhaust_sequence (Z h) W.a d 0 W.cofinal u
  exact ⟨i,((C.on_chart h 0 (C.coord W i)).inv m).mpr hi⟩

def route (hz : 0 ∈ L)
    (hd : d ∈ C.plane.direction) {p : D.ReducedBuilding} (hp : p ∈ C.region) :
    (C.model h 0).Route p (C.subgroup (positive D.i d)) (C.subgroup (positive D.i (-d))) where
  pt i := C.chartAt (C.coord W i)
  inside i := C.chart_inside (C.coord_in W i)
  initial := C.initial_group h W hz hp
  step i := C.direction h 0 (C.coord_in W i) (C.coord_in W (i+1)) hd
    (Slice.linear_step h.data 0 W.a d (W.mono.monotone (Nat.le_succ i)))
  normal i := C.subgroup (positive D.i (W.normal i))
  opposite i := C.subgroup (positive D.i (-(W.normal i)))
  transverse i := C.direction h 0 (C.coord_in W i) (C.coord_in W (i+1)) (C.normal_dir W i)
    (C.next_step h W hz i)
  exhaust _ hm := C.exhaust_walk h W hm

end Frame

end CuspidalInduction.RootMotion.Actual
