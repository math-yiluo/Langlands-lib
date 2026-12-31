import Langlands.Representation.CuspidalInduction.EndpointSupport
import Langlands.Representation.CuspidalInduction.EndpointSpan

/-! A common apartment through the other endpoint, chosen so that
its coordinates on the initial facet agree with the prescribed ones. -/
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
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)


variable (hz : 0 ∈ L)
include h hz

theorem thru (z : D.ReducedBuilding) :
    ∃ (g : rationalPoints G) (y : D.Apartment),
      g • D.apartmentMap y = z ∧
      ∀ w ∈ facet (cuts D L) C.a, g • D.apartmentMap w = C.chartAt w := by
  obtain ⟨⟨j,p,q,e,rfl⟩⟩ := pair h (C.chartAt C.a) z
  obtain ⟨v,hv⟩ := exists_general D (vectorSpan ℝ (facet (cuts D L) p))
  let R : Frame D L := ⟨j,p,v,hv⟩
  have eq : C.region = R.region := congrArg (cell D L) e.symm
  obtain ⟨n,_,move⟩ := C.change h R hz eq
  refine ⟨j * n.val,n⁻¹ • q,?_,?_⟩
  · rw [mul_smul,D.normalizer_smul_apartmentMap,smul_inv_smul]
  intro w hw
  have at_w := move w hw
  rw [← h.tr.standard] at at_w
  have fixed := ((Connected.belongs D).mp at_w).2
  change (C.g⁻¹ * (j * n.val)) • D.apartmentMap w = D.apartmentMap w at fixed
  rw [mul_smul,inv_smul_eq_iff] at fixed
  exact fixed

theorem common_span
    (z : D.ReducedBuilding) {S : Set D.ReducedBuilding} :
    letI := h.metric
    ∀ (_ : C.region ∈ (strata h hz).top S), seg D (C.chartAt C.a) z ⊆ S →
      ∃ (g : rationalPoints G) (y : D.Apartment), y ∈ C.plane ∧
        g • D.apartmentMap y = z ∧
        ∀ w ∈ facet (cuts D L) C.a, g • D.apartmentMap w = C.chartAt w := by
  let _ := h.metric
  intro top hit
  obtain ⟨g,y,e,agree⟩ := C.thru h hz z
  let R : Frame D L := ⟨g,C.a,C.v,C.general⟩
  have eq : R.chartAt R.a = C.chartAt C.a := agree C.a (mem_facet_self _ _)
  have region : R.region = C.region := congrArg (cell D L) eq
  have ep : R.chartAt y = z := e
  refine ⟨g,y,?_,e,agree⟩
  apply R.end_of_segment h hz y (S := S)
  · rw [region]; exact top
  rw [eq,ep]
  exact hit

end Frame
end CuspidalInduction.RootMotion.Actual
