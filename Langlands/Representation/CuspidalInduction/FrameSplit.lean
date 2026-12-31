import Langlands.Representation.CuspidalInduction.FrameRay

/-! For a change fixing a ray, remove the middle factor on the
original apartment. Keep both radical comparisons explicit. -/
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
variable {L : List ℝ≥0} {C : Frame D L}
namespace Leg
variable (R : C.Leg)

def outward := C.subgroup (positive D.i R.d)
def inward := C.subgroup (positive D.i (-R.d))

include h in
theorem split (k : rationalPoints G)
    (hk : C.g⁻¹ * k * C.g ∈ D.parahoricAt R.a) (fx : ∀ t, 0 ≤ t → k • R.run t = R.run t) :
    ∃ u ∈ R.outward, u • C.chartAt R.a = C.chartAt R.a ∧
      (C.shiftBy u).chartAt R.other = (C.shiftBy k).chartAt R.other ∧
      MovesGroup k R.outward R.outward ∧
      (C.shiftBy k).subgroup (positive D.i (-R.d)) =
      (C.shiftBy u).subgroup (positive D.i (-R.d)) := by
  have fp : FixesPath (track D R.a R.d) (C.g⁻¹ * k * C.g) := by
    intro t ht
    rw [mul_smul,mul_smul,inv_smul_eq_iff]
    exact fx t ht
  obtain ⟨u,hu,l,hl,eq⟩ := split_ray h R.a R.d hk fp
  let w := C.g*u*C.g⁻¹
  have wg : w*C.g = C.g*u := by unfold w; group
  have kg : k*C.g = C.g*u*l := by rw [mul_assoc,eq]; group
  have same (a : D.Apartment) (f : l • D.apartmentMap a = D.apartmentMap a) :
      (C.shiftBy w).chartAt a = (C.shiftBy k).chartAt a := by
    change (w*C.g) • _ = (k*C.g) • _
    rw [wg,kg,mul_smul (C.g*u),f]
  refine ⟨w,((C.move _) _).mp hu.1,?_,same _ ?_,?_,?_⟩
  · unfold chartAt
    rw [← mul_smul,wg,mul_smul,(parahoric_fixed h hu.2).2]
  · apply middle_fixed h R.a R.d hl
    rw [other,vadd_vsub,← neg_one_smul ℝ R.d]
    exact parallel_mul (P := D) R.d (-1)
  · have norm := (MovesGroup.same hu.1).mul (h.data.normalizes R.d l hl.1)
    have e := ((C.move _).mul norm).mul (C.move _).inv
    rw [eq,show C.g*(C.g⁻¹*k*C.g)*C.g⁻¹ = k by group] at e
    exact e
  · have mov := (C.shiftBy w).move (positive D.i (-R.d))
    have a := mov.mul (h.data.normalizes_opposite R.d l hl.1)
    change MovesGroup (w*C.g*l) _ _ at a
    rw [wg,← kg] at a
    exact ((C.shiftBy k).move _).unique_target a

end Leg
end Frame

end CuspidalInduction.RootMotion.Actual
