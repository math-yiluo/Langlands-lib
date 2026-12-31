import Langlands.Representation.CuspidalInduction.AxisPassage

/-! Orient the two lines from left to right, reversing only the
first outward ray. Its translating element belongs to the negative subgroup. -/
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

namespace Frame.Leg
variable {L : List ℝ≥0} {C B : Frame D L} (R : C.Leg) (T : B.Leg)

def left_axis (u : rationalPoints G) : (C.shiftBy u).Axis :=
  ⟨R.a,-R.d,R.ha,C.plane.direction.neg_mem R.tangent⟩

def right_axis : B.Axis := ⟨T.a,T.d,T.ha,T.tangent⟩

theorem axes {x z : D.ReducedBuilding}
    (ne : x ≠ z) (hx : C.chartAt R.a = x) (hz : B.chartAt T.a = z) :
    letI := h.metric
    EndRay x z R.run → dist (C.chartAt R.p) x = dist x z →
    EndRay z x T.run → dist (B.chartAt T.p) z = dist z x →
    ∃ u : rationalPoints G, u • x = x ∧ u ∈ (R.left_axis u).minus ∧
      (R.left_axis u).atTime 0 = x ∧ (R.left_axis u).atTime 1 = z ∧
      T.right_axis.atTime 0 = z ∧ (R.left_axis u).plus = T.right_axis.plus := by
  let _ := h.metric
  intro fp dl fq dr
  obtain ⟨u,hu,fx,ez,same⟩ := R.match_rays h T ne hx hz fp dl fq dr
  refine ⟨u,fx,?_,?_,?_,T.right_axis.origin.trans hz,same⟩
  · change u ∈ (C.shiftBy u).subgroup (positive D.i (- -R.d))
    rw [neg_neg]
    simpa only [mul_inv_cancel_right] using
      ((C.shift_subgroup u (positive D.i R.d)) u).mp hu
  · rw [Axis.origin]
    change (u*C.g) • D.apartmentMap R.a = x
    rw [mul_smul]
    exact (congrArg (fun p => u • p) hx).trans fx
  rw [Axis.atTime,ray,one_smul]
  exact ez

end Frame.Leg

end CuspidalInduction.RootMotion.Actual
