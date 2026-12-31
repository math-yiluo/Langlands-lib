import Langlands.Representation.CuspidalInduction.CompactCharts

/-! The strata of the actual building for a finite list of depths.
Finiteness is proved locally in the metric topology. -/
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

variable {L M : List ℝ≥0} (hz : 0 ∈ L)
include hz

theorem cell_finite :
    letI := h.metric
    LocallyFinite (fun i : Set.range (cell D L) => i.val) := by
  let _ := h.metric
  apply CutSpace.locally_finite _ (fun _ _ => cell_same h hz)
  intro p
  obtain ⟨g,o,rfl⟩ := D.exists_smul_apartmentMap p
  let x := g • D.apartmentMap o
  let K : Set (rationalPoints G) := D.compactStabilizer x
  let C := fun a : D.Apartment => cell D L (g • D.apartmentMap a)
  have eq (a b) (r : facetRel (cuts D L) a b) : C a = C b :=
    (cell_same h hz ⟨g,a,b,rfl,rfl,r⟩).symm
  have fin := CutSpace.finite_star (cuts D L) o (cut_bounded h L o (fun _ => 0)) C eq
  have all : (⋃ c ∈ C '' {a | o ∈ facetClosure (cuts D L) a},
      (fun k : rationalPoints G => k • c) '' K).Finite := by
    apply fin.biUnion
    rintro _ ⟨a,_,rfl⟩
    exact finite_translates h L x _
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff.mp (cut_near h L o)
  refine ⟨Metric.ball x ε,Metric.ball_mem_nhds x he,all.subset ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨k,hk,a,rfl⟩ := compact_change h g o y
  have fx : k • x = x := (D.mem_compactStabilizer.mp hk).2
  have small : dist a o < ε := by
    change dist (k • (g • D.apartmentMap a)) x < ε at hy
    have e : dist (k • (g • D.apartmentMap a)) (k • x) =
        dist (g • D.apartmentMap a) x := action_dist h k _ _
    rw [← fx,e] at hy
    exact ((chart_iso h g).dist_eq a o).symm.trans_lt hy
  exact Set.mem_biUnion (Set.mem_image_of_mem C (ball small)) ⟨k,hk,cell_image L _ k⟩

def strata {L : List ℝ≥0} (hz : 0 ∈ L) :
    letI := h.metric
    Strata D.ReducedBuilding := by
  let _ := h.metric
  exact {
    cell := cell D L
    grade := grade D L
    inside := cell_inside L
    same := cell_same h hz
    rank := grade_same h hz
    bounded := ⟨_,grade_bound L⟩
    vertex := cell_vertex h hz
    finite := cell_finite h hz
    frontier := cell_frontier h hz }

theorem whole :
    letI := h.metric
    (strata h hz).WholeFaces := by
  let _ := h.metric
  exact cell_whole h hz

theorem subdivide (hm : 0 ∈ M) (sub : L ⊆ M) :
    letI := h.metric
    (strata h hz).Refined (strata h hm) := by
  let _ := h.metric
  exact Strata.subdivide _ _ (cell_mono sub) (grade_local h hm hz) (grade_local h hz hm)

end CuspidalInduction.RootMotion.Actual
