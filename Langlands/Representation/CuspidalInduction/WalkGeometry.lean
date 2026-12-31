import Langlands.Representation.CuspidalInduction.WalkRoute
import Langlands.Representation.CuspidalInduction.TranslatedSwitch

/-! Prove the route geometry at every step, using support only on
the segment appearing in the crossing test. -/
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

theorem geometry_route
    (hd : d ∈ C.plane.direction) {p : D.ReducedBuilding} (hp : p ∈ C.region)
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R) :
    letI := h.metric
    CutSpace.rank (cuts D L) C.a = (strata h hz).dim R →
      (C.route h W hz hd hp).Geometry (seg D) R := by
  let _ := h.metric
  intro rank i m hm small path
  rcases W.step i with same|⟨q,ac⟩
  · have eq : strict h (C.chartAt (C.coord W i)) 0 =
        strict h (C.chartAt (C.coord W (i+1))) 0 := by
      rw [← (C.on_chart h 0 _).eq_map,← (C.on_chart h 0 _).eq_map]
      exact congrArg _ (apartment_const (Z h) hz same).2
    apply (small ⟨hm.1,?_⟩).elim
    change m ∈ strict h (C.chartAt (C.coord W i)) 0
    rw [eq]
    exact hm.2
  have wy : W.normal i ∈ vectorSpan ℝ (facet (cuts D L) (C.coord W i)) := by
    rw [C.span_eq]; exact C.normal_dir W i
  have wz : W.normal i ∈ vectorSpan ℝ (facet (cuts D L) (C.coord W (i+1))) := by
    rw [C.span_eq]; exact C.normal_dir W i
  have high : CutSpace.rank (cuts D L) (C.coord W i) = (strata h hz).dim R := by
    rw [CutSpace.rank,C.span_eq,plane,direction_affineSpan]; exact rank
  exact C.translated_switch h hz ac wy wz inv high m hm small path

end Frame

end CuspidalInduction.RootMotion.Actual
