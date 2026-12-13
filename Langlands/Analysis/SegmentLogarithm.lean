import Langlands.Analysis.SmoothIntervalIntegralOn
import Langlands.Analysis.OneParameterExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A logarithm on the domain of invertible segments -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open MeasureTheory Set Filter NormedSpace
open scoped ContDiff Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The elements joined to the identity by a straight segment of units. -/
def segmentLogDomain (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : Set A :=
  {a | ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (a - 1))}

/-- Integrate the logarithmic derivative on the segment from `1` to `a`. -/
def segmentLog (a : A) : A :=
  ∫ t : ℝ in 0..1, Ring.inverse (1 + t • (a - 1)) * (a - 1)

omit [CompleteSpace A] in
@[simp] theorem one_mem_segmentLogDomain : (1 : A) ∈ segmentLogDomain A := by
  simp [segmentLogDomain]

omit [CompleteSpace A] in
@[simp] theorem segmentLog_one : segmentLog (1 : A) = 0 := by simp [segmentLog]

private theorem segmentLog_open_aux :
    IsOpen {p : A × ℝ | IsUnit (1 + p.2 • (p.1 - 1))} :=
  Units.isOpen.preimage (show Continuous (fun p : A × ℝ => 1 + p.2 • (p.1 - 1)) by fun_prop)

theorem isOpen_segmentLogDomain : IsOpen (segmentLogDomain A) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  have hsub : {a} ×ˢ Icc (0 : ℝ) 1 ⊆ {p : A × ℝ | IsUnit (1 + p.2 • (p.1 - 1))} := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = a at hx
    subst x
    exact ha t ht
  obtain ⟨u,v,hu,_,ha',hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    segmentLog_open_aux hsub
  exact ⟨u, fun x hx t ht => @h (x,t) ⟨hx,hv ht⟩, hu, ha' rfl⟩

theorem contDiffOn_segmentLog : ContDiffOn ℝ ∞ segmentLog (segmentLogDomain A) := by
  refine (contDiffOn_intervalIntegral_open_domain (isOpen_segmentLogDomain (A := A)) (zero_le_one : (0 : ℝ) ≤ 1)
    (segmentLog_open_aux (A := A)) (fun ⦃p⦄ hp => hp.1 p.2 hp.2)
    (h := fun p : A × ℝ => Ring.inverse (1 + p.2 • (p.1 - 1)) * (p.1 - 1)) ?_).1
  refine ContDiffOn.mul ?_ (by fun_prop)
  intro x hx
  have h : ContDiffAt ℝ ∞ Ring.inverse (1 + x.2 • (x.1 - 1)) :=
    contDiffAt_ringInverse ℝ (show IsUnit (1 + x.2 • (x.1 - 1)) from hx).unit
  exact (h.comp x (show ContDiffAt ℝ ∞ (fun p : A × ℝ => 1 + p.2 • (p.1 - 1)) x by fun_prop)).contDiffWithinAt

private theorem commute_segmentLog_integral {M : ℝ → A} {Z : A} (hZ : ∀ s, Commute Z (M s))
    {t : ℝ} (hint : IntervalIntegrable M volume 0 t) : Commute Z (∫ s in 0..t, M s) := by
  have hl := (ContinuousLinearMap.mul ℝ A Z).intervalIntegral_comp_comm hint
  have hr := ((ContinuousLinearMap.mul ℝ A).flip Z).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  change Z * (∫ s in 0..t, M s) = (∫ s in 0..t, M s) * Z
  rw [← hl, ← hr]
  exact intervalIntegral.integral_congr fun s _ => (hZ s).eq

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
private theorem commute_inverse_right {x y : A} (h : Commute x y) :
    Commute x (Ring.inverse y) := by
  by_cases hy : IsUnit y
  · obtain ⟨u,rfl⟩ := hy
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hy]
    exact Commute.zero_right _

omit [CompleteSpace A] in
private theorem commute_resolvents (x : A) (s t : ℝ) :
    Commute (Ring.inverse (1 + s • x) * x) (Ring.inverse (1 + t • x) * x) := by
  have h (u : ℝ) := commute_inverse_right ((Commute.one_right x).add_right
    ((Commute.refl x).smul_right u))
  exact (commute_inverse_right ((Commute.one_right _).add_right
    ((h s).symm.smul_right t)) |>.mul_right (h s).symm).mul_left ((h t).mul_right (Commute.refl x))

private theorem deriv_exp_commuting_curve {L : ℝ → A} {t : ℝ} {D : A}
    (hd : HasDerivAt L D t) (h : ∀ᶠ u in 𝓝 t, Commute (L t) (L u)) :
    HasDerivAt (fun u => exp (L u)) (exp (L t) * D) t := by
  have h0 : HasFDerivAt exp (1 : A →L[ℝ] A) (L t - L t) := by
    rw [sub_self]
    exact hasFDerivAt_exp_zero
  have hp := (h0.comp_hasDerivAt t (hd.sub_const (L t))).const_mul (exp (L t))
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [h] with u hu
  change exp (L u) = exp (L t) * exp (L u - L t)
  rw [← OneParameter.exp_add_of_commute_real (hu.sub_right (Commute.refl _)), add_sub_cancel]

theorem exp_segmentLog {a : A} (ha : a ∈ segmentLogDomain A) : exp (segmentLog a) = a := by
  let x := a - 1
  let V := {s : ℝ | IsUnit (1 + s • x)}
  have hv : IsOpen V := Units.isOpen.preimage (show Continuous (fun s : ℝ => 1 + s • x) by fun_prop)
  have hs : Icc (0 : ℝ) 1 ⊆ V := fun ⦃t⦄ ht => ha t ht
  let M := fun t : ℝ => Ring.inverse (1 + t • x) * x
  let L := fun t : ℝ => ∫ s in 0..t, M s
  have hc : ContinuousOn M V := by
    intro t ht
    have hi : ContinuousAt Ring.inverse (1 + t • x) :=
      (differentiableAt_inverse (𝕜 := ℝ) (show IsUnit (1 + t • x) from ht)).continuousAt
    exact ((hi.comp (f := fun s : ℝ => 1 + s • x) (show ContinuousAt (fun s : ℝ => 1 + s • x) t by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have hi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IntervalIntegrable M volume 0 t := by
    apply ContinuousOn.intervalIntegrable (hc.mono _)
    rw [uIcc_of_le ht.1]
    exact (Icc_subset_Icc_right ht.2).trans hs
  let F (t : ℝ) := exp (-L t) * (1 + t • x)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F 0 t := by
    have ht' := Ioo_subset_Icc_self ht
    have hV := hv.mem_nhds (hs ht')
    have hL : HasDerivAt L (M t) t := intervalIntegral.integral_hasDerivAt_right (hi ht')
      (hc.stronglyMeasurableAtFilter hv t (hs ht')) (hc.continuousAt hV)
    have hcomm : ∀ᶠ u in 𝓝 t, Commute (-L t) (-L u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (commute_segmentLog_integral (fun r => (commute_segmentLog_integral
        (commute_resolvents x r) (hi ht')).symm) (hi (Ioo_subset_Icc_self hu))).neg_left.neg_right
    have he := deriv_exp_commuting_curve hL.neg hcomm
    have hm : M t * (1 + t • x) = x := by
      unfold M
      rw [mul_assoc, ((Commute.one_right x).add_right ((Commute.refl x).smul_right t)).eq,
        ← mul_assoc, Ring.inverse_mul_cancel _ (hs ht'), one_mul]
    have hprod := he.mul (((hasDerivAt_id' t).smul_const x).const_add (1 : A))
    rw [mul_assoc, neg_mul, hm, one_smul, mul_neg, neg_add_cancel] at hprod
    exact hprod
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hL : ContinuousOn L (Icc (0 : ℝ) 1) := by
      intro t ht
      exact (intervalIntegral.integral_hasDerivAt_right (hi ht)
        (hc.stronglyMeasurableAtFilter hv t (hs ht))
        (hc.continuousAt (hv.mem_nhds (hs ht)))).continuousAt.continuousWithinAt
    have he : Continuous (exp : A → A) :=
      continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt
    exact (he.comp_continuousOn hL.neg).mul (by fun_prop)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd
    (intervalIntegrable_const (c := (0 : A)))
  have hh : exp (-segmentLog a) * a = 1 := by
    simpa [F, L, M, x, segmentLog, sub_eq_zero] using heq.symm
  have hmul := congrArg (exp (segmentLog a) * ·) hh
  rw [← mul_assoc, ← OneParameter.exp_add_of_commute_real (Commute.refl _).neg_right,
    add_neg_cancel, exp_zero, one_mul, mul_one] at hmul
  exact hmul.symm

omit [CompleteSpace A] in
theorem map_mem_segmentLogDomain (e : A →ₐ[ℝ] A) {x : A} (hx : x ∈ segmentLogDomain A) :
    e x ∈ segmentLogDomain A := by
  intro t ht
  simpa only [map_add, map_sub, map_one, map_smul] using (hx t ht).map e

theorem map_segmentLog (e : A →ₐ[ℝ] A) (he : Continuous e) {x : A} (hx : x ∈ segmentLogDomain A) :
    e (segmentLog x) = segmentLog (e x) := by
  let E : A →L[ℝ] A := ⟨e.toLinearMap, he⟩
  let M := fun t : ℝ => Ring.inverse (1 + t • (x-1)) * (x-1)
  have hM : IntervalIntegrable M volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hi := (differentiableAt_inverse (𝕜 := ℝ) (hx t ht)).continuousAt
    exact ((hi.comp (f := fun s : ℝ => 1 + s • (x-1)) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  change E (∫ t in 0..1, M t) = _
  rw [← E.intervalIntegral_comp_comm hM, segmentLog]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change e (Ring.inverse (1 + t • (x-1)) * (x-1)) = _
  rw [map_mul, (hx t ht).map_ringInverse e, map_add, map_smul, map_sub, map_one]

/-- The branch of the exponential selected by the segment logarithm. -/
def segmentExpDomain (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : Set A :=
  segmentLog '' segmentLogDomain A

theorem segmentLog_exp {x : A} (hx : x ∈ segmentExpDomain A) : segmentLog (exp x) = x := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [exp_segmentLog ha]

theorem exp_mem_segmentLogDomain {x : A} (hx : x ∈ segmentExpDomain A) : exp x ∈ segmentLogDomain A := by
  obtain ⟨a,ha,rfl⟩ := hx
  rwa [exp_segmentLog ha]

omit [CompleteSpace A] in
@[simp] theorem zero_mem_segmentExpDomain : (0 : A) ∈ segmentExpDomain A :=
  ⟨1, one_mem_segmentLogDomain, segmentLog_one⟩

theorem isOpen_segmentExpDomain [FiniteDimensional ℝ A] : IsOpen (segmentExpDomain A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,ha,rfl⟩
  have hU := isOpen_segmentLogDomain.mem_nhds ha
  have hd := (contDiffOn_segmentLog.contDiffAt hU).hasStrictFDerivAt (by simp)
  have he := (exp_analytic (𝕂 := ℝ) (segmentLog a)).differentiableAt.hasFDerivAt
  have heq : exp ∘ segmentLog =ᶠ[𝓝 a] id := by
    filter_upwards [hU] with x hx using exp_segmentLog hx
  have hleft := ((he.comp a hd.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_id (𝕜 := ℝ) a)
  have hinj : Function.Injective (fderiv ℝ segmentLog a) := by
    intro x y hxy
    exact (show Function.LeftInverse (fderiv ℝ exp (segmentLog a)) (fderiv ℝ segmentLog a) from
      fun z => DFunLike.congr_fun hleft z).injective hxy
  have hsurj := LinearMap.surjective_of_injective (f := (fderiv ℝ segmentLog a).toLinearMap) hinj
  rw [← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)]
  exact image_mem_map hU

end Langlands.Analysis
