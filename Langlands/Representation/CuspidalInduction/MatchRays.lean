import Langlands.Representation.CuspidalInduction.FrameReflect
import Langlands.Representation.CuspidalInduction.FrameSplit

/-! Compare the two forward radicals in a common apartment. On the
left only the outward unipotent factor will move the old model. -/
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
variable {L : List ℝ≥0} (C B : Frame D L)
include h in
theorem compare_root (same : C.g • D.apartmentImage = B.g • D.apartmentImage)
    {x z a b : D.Apartment} (ex : C.chartAt x = B.chartAt a)
    (ez : C.chartAt z = B.chartAt b) :
    C.subgroup (positive D.i (z -ᵥ x)) = B.subgroup (positive D.i (b -ᵥ a)) := by
  have hn : B.g⁻¹ * C.g ∈ normalizerPoints D.i := by
    apply D.toValuationBuildingData.hasNormalizerApartmentStabilizer_iff.mp
      h.tr.normalizer
    rw [mul_smul,same,inv_smul_smul]
  let n : normalizerPoints D.i := ⟨_,hn⟩
  have en : B.g * n.val = C.g := mul_inv_cancel_left _ _
  have act (p q : D.Apartment) (e : C.chartAt p = B.chartAt q) : n • p = q := by
    apply B.chart_injective h
    unfold chartAt
    rw [← D.normalizer_smul_apartmentMap,← mul_smul,en]
    exact e
  have dv : translationAction D.i n (z -ᵥ x) = b -ᵥ a := by
    rw [← act z b ez,← act x a ex]
    exact (D.normalizerAction n).toAffineMap.linear_apply_vsub z x
  have m := transports D.i n (0 < ·) (z -ᵥ x)
  rw [dv] at m
  have w := (B.move _).mul m
  rw [en] at w
  exact (C.move _).unique_target w

namespace Leg
variable {C B} (R : C.Leg) (T : B.Leg)
theorem match_rays {x z : D.ReducedBuilding}
    (ne : x ≠ z) (hx : C.chartAt R.a = x) (hz : B.chartAt T.a = z) :
    letI := h.metric
    EndRay x z R.run → dist (C.chartAt R.p) x = dist x z →
    EndRay z x T.run → dist (B.chartAt T.p) z = dist z x →
    ∃ u ∈ R.outward, u • x = x ∧ (C.shiftBy u).chartAt R.other = z ∧
      (C.shiftBy u).subgroup (positive D.i (-R.d)) = T.outward := by
  let _ := h.metric
  subst x z
  intro left dl right dr
  obtain ⟨g,both⟩ := apartment_rays h ne R.run T.run left right
  have apt : D.IsApartment (g • D.apartmentImage) := ⟨g,rfl⟩
  obtain ⟨xp,zp⟩ := both 0 le_rfl
  rw [R.base] at xp
  rw [T.base] at zp
  obtain ⟨k,hk,ak,fk,zk⟩ := R.lift h apt zp (fun t ht => (both t ht).1) left dl
  obtain ⟨j,hj,aj,fj,xj⟩ := T.lift h apt xp (fun t ht => (both t ht).2) right dr
  obtain ⟨u,hu,fx,mz,_,e⟩ := R.split h k hk fk
  obtain ⟨_,_,_,_,change,_⟩ := T.split h j hj fj
  have xk : (C.shiftBy k).chartAt R.a = C.chartAt R.a :=
    (mul_smul k C.g _).trans (by have w := fk 0 le_rfl; rw [R.base] at w; exact w)
  have zj : (B.shiftBy j).chartAt T.a = B.chartAt T.a :=
    (mul_smul j B.g _).trans (by have w := fj 0 le_rfl; rw [T.base] at w; exact w)
  refine ⟨u,hu,fx,mz.trans zk,?_⟩
  have same := (C.shiftBy k).compare_root h (B.shiftBy j) (ak.trans aj.symm)
    (xk.trans xj.symm) (zk.trans zj.symm)
  rw [show R.other -ᵥ R.a = -R.d by rw [other,vadd_vsub],
    show T.a -ᵥ T.other = T.d by rw [← neg_vsub_eq_vsub_rev,other,vadd_vsub,neg_neg]] at same
  exact e.symm.trans (same.trans ((B.shift_subgroup j _).unique_target change))

end Leg
end Frame

end CuspidalInduction.RootMotion.Actual
