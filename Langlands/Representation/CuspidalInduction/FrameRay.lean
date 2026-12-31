import Langlands.Representation.CuspidalInduction.ApartmentRays

/-! Extend an incident endpoint in its given plane and record the
coordinates of the entire outward ray in that same apartment. -/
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
variable {L : List ℝ≥0} (C : Frame D L)
open AffineMap

theorem closed_inside (hz : 0 ∈ L) :
    letI := h.metric
    closure C.region ⊆ C.points := by
  let _ := h.metric
  change closure (cell D L (C.g • D.apartmentMap C.a)) ⊆ _
  rw [cell_closure h hz]
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨w,?_,rfl⟩
  apply CutSpace.in_plane (cut_near h L C.a)
  intro ψ hψ e
  exact sign_eq_zero_iff.mp ((hw ψ hψ).elim id (fun v => v.trans (sign_eq_zero_iff.mpr e)))

structure Leg where
  a : D.Apartment
  p : D.Apartment
  ha : a ∈ C.plane
  hp : p ∈ C.plane

namespace Leg
variable {C} (R : C.Leg)
def d := R.p -ᵥ R.a
def run (t : ℝ) := C.chartAt (lineMap R.a R.p t)
def other := (-R.d) +ᵥ R.a

theorem tangent : R.d ∈ C.plane.direction := C.plane.vsub_mem_direction R.hp R.ha

theorem other_mem : R.other ∈ C.plane :=
  C.plane.vadd_mem_of_mem_direction (C.plane.direction.neg_mem R.tangent) R.ha

theorem base : R.run 0 = C.chartAt R.a := by rw [run,lineMap_apply_zero]
theorem one : R.run 1 = C.chartAt R.p := by rw [run,lineMap_apply_one]

theorem ordered (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) :
    letI := h.metric
    dist (C.chartAt R.a) (R.run b) =
      dist (C.chartAt R.a) (R.run a) + dist (R.run a) (R.run b) := by
  let _ := h.metric
  have m (p q : D.Apartment) : dist (C.chartAt p) (C.chartAt q) = dist p q :=
    (chart_iso h C.g).dist_eq _ _
  rw [run,run,m,m,m,dist_left_lineMap,dist_left_lineMap,dist_lineMap_lineMap,Real.dist_eq,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ha.trans ab),abs_of_nonneg ha,
    abs_of_nonpos (sub_nonpos.mpr ab)]
  ring

end Leg

theorem leg (hz : 0 ∈ L)
    {x z : D.ReducedBuilding} {S : Set D.ReducedBuilding} (ne : x ≠ z) :
    letI := h.metric
    C.region ∈ (strata h hz).top S → seg D (C.chartAt C.a) z ⊆ S → x ∈ closure C.region →
      ∃ R : C.Leg, C.chartAt R.a = x ∧ EndRay x z R.run ∧ dist (C.chartAt R.p) x = dist x z := by
  let _ := h.metric
  intro top hit hx
  obtain ⟨_,⟨p,hp,rfl⟩,dl,ds⟩ := C.extend h hz top hit hx
  obtain ⟨a,ha,ea⟩ := C.closed_inside h hz hx
  let R : C.Leg := ⟨a,p,ha,hp⟩
  refine ⟨R,ea,⟨R.base.trans ea,?_,?_,?_⟩,dl⟩
  · rw [R.one]
    exact Ne.symm (dist_pos.mp (dl.trans_gt (dist_pos.mpr ne)))
  · rw [R.one]
    exact ds
  · rw [← ea]
    exact R.ordered h

end Frame

end CuspidalInduction.RootMotion.Actual
