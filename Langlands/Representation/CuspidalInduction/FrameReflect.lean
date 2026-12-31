import Langlands.Representation.CuspidalInduction.FrameRay

/-! The connected change of apartment along an outward ray reads
the opposite endpoint in the reflected coordinate. -/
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

theorem reflected (a p q : D.Apartment) :
    letI := h.metric
    dist (C.chartAt p) (C.chartAt a) = dist (C.chartAt a) (C.chartAt q) →
    dist (C.chartAt p) (C.chartAt q) =
      dist (C.chartAt p) (C.chartAt a) + dist (C.chartAt a) (C.chartAt q) →
    q = (-(p -ᵥ a)) +ᵥ a := by
  let _ := h.metric
  intro eq sum
  have hi : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨l,r⟩ := (straight_metric h).length (C.chartAt p) (C.chartAt q) _ hi
  have mid : line h (C.chartAt p) (C.chartAt q) (1/2) = C.chartAt a :=
    Langlands.Geometry.Metric.KP.eq_of_dist_eq_of_dist_add_eq (straight_metric h).npc
      (x := C.chartAt p) (y := C.chartAt q) (l.trans (by linarith))
      (r.trans (by linarith)) (by rw [l,r]; ring)
  have e : lineMap p q (1/2 : ℝ) = a := by
    apply C.chart_injective h
    exact (formula h C.g p q _ hi).symm.trans mid
  have t : (1/2 : ℝ) • (q -ᵥ p) = a -ᵥ p := by
    rw [← e,lineMap_apply,vadd_vsub]
  have two : q -ᵥ p = (2:ℝ) • (a -ᵥ p) := by
    rw [← t,smul_smul]
    norm_num
  have d : q -ᵥ a = -(p -ᵥ a) := by
    rw [neg_vsub_eq_vsub_rev,← vsub_sub_vsub_cancel_right q a p,two,two_smul,add_sub_cancel_right]
  rw [← d,vsub_vadd]

namespace Leg
variable {C} (R : C.Leg)

theorem lift {z : D.ReducedBuilding}
    {A : Set D.ReducedBuilding} (apt : D.IsApartment A) (hz : z ∈ A)
    (run : ∀ t, 0 ≤ t → R.run t ∈ A) :
    letI := h.metric
    EndRay (C.chartAt R.a) z R.run → dist (C.chartAt R.p) (C.chartAt R.a) =
      dist (C.chartAt R.a) z →
      ∃ k : rationalPoints G, C.g⁻¹ * k * C.g ∈ D.parahoricAt R.a ∧ (C.shiftBy k).g • D.apartmentImage = A ∧
        (∀ t, 0 ≤ t → k • R.run t = R.run t) ∧ (C.shiftBy k).chartAt R.other = z := by
  let _ := h.metric
  intro er len
  have xA := run 0 le_rfl
  rw [R.base] at xA
  obtain ⟨b,rfl⟩ := apt
  obtain ⟨n,all⟩ := apartment_change h C.g b
  let k := b * n.val * C.g⁻¹
  have kg : k * C.g = b * n.val := inv_mul_cancel_right _ _
  have member (y : D.Apartment) (hy : C.chartAt y ∈ b • D.apartmentImage) :
      C.g⁻¹ * k * C.g ∈ D.parahoricAt y := by
    rw [mul_assoc,kg]
    exact all _ hy
  have same : (C.shiftBy k).g • D.apartmentImage = b • D.apartmentImage := by
    change (k * C.g) • D.apartmentImage = _
    rw [kg,mul_smul]
    rw [MulAction.mem_stabilizer_iff.mp (D.toValuationBuildingData.normalizerPoints_le_stabilizer_apartmentImage n.property)]
  have fix (t : ℝ) (ht : 0 ≤ t) : k • R.run t = R.run t := by
    have fx := (parahoric_fixed h (member _ (run t ht))).2
    rw [mul_smul,mul_smul,inv_smul_eq_iff] at fx
    exact fx
  refine ⟨k,member _ xA,same,fix,?_⟩
  rw [← same] at hz
  obtain ⟨_,⟨q,rfl⟩,eq⟩ := hz
  have ha : (C.shiftBy k).chartAt R.a = C.chartAt R.a :=
    (mul_smul k C.g _).trans (by have w := fix 0 le_rfl; rw [R.base] at w; exact w)
  have hp : (C.shiftBy k).chartAt R.p = C.chartAt R.p := by
    have m := fix 1 zero_le_one
    rw [R.one] at m
    exact (mul_smul k C.g _).trans m
  change (C.shiftBy k).chartAt q = z at eq
  have ep := er.straight
  rw [R.one] at ep
  have co : q = R.other := (C.shiftBy k).reflected h R.a R.p q
    (by rw [ha,hp,eq]; exact len) (by rw [ha,hp,eq]; exact ep)
  exact co ▸ eq

end Leg
end Frame

end CuspidalInduction.RootMotion.Actual
