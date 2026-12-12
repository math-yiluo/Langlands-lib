import Langlands.Representation.RealReductive.CasimirProfileDivisionStatement
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Proof of division of a Casimir multiplier at a transform zero -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval

namespace Langlands.RealReductive

set_option autoImplicit false

private def exponentialWeight (c : ℂ) (x : ℝ) : ℂ := Complex.exp (c * x)

private theorem contDiff_exponentialWeight (c : ℂ) :
    ContDiff ℝ ∞ (exponentialWeight c) := by
  unfold exponentialWeight
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem hasDerivAt_exponentialWeight (c : ℂ) (x : ℝ) :
    HasDerivAt (exponentialWeight c) (c * exponentialWeight c x) x := by
  have h := hasDerivAt_const_mul (x := (x : ℂ)) c
  rw [mul_comm c]
  exact h.cexp.comp_ofReal

private def profileLaplace (f : ℝ → ℂ) (c : ℂ) : ℂ :=
  ∫ x, exponentialWeight c x * f x

private theorem compact_of_support_in_interval {f : ℝ → ℂ} {r : ℝ}
    (hf : support f ⊆ Icc (-r) r) : HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc fun _ hx => notMem_support.mp fun hx' => hx (hf hx')

private theorem exists_compact_profile_primitive {g : ℝ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hg : ContDiff ℝ ∞ g) (hs : support g ⊆ Icc (-r) r)
    (c : ℂ) (hMoment : profileLaplace g (-c) = 0) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ support f ⊆ Icc (-r) r ∧
      ∀ x, deriv f x - c * f x = g x := by
  let w (x : ℝ) := exponentialWeight (-c) x * g x
  let primitive (x : ℝ) := ∫ t in -r..x, w t
  have hw : ContDiff ℝ ∞ w := (contDiff_exponentialWeight _).mul hg
  have hwzero (x : ℝ) (hx : x ∉ Icc (-r) r) : w x = 0 := by
    have hzero : g x = 0 := notMem_support.mp fun hx' => hx (hs hx')
    simp [w, hzero]
  have hPrimitive (x : ℝ) : HasDerivAt primitive (w x) x :=
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuous.continuousAt
  have hSmooth : ContDiff ℝ ∞ primitive := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hPrimitive x).differentiableAt, ?_⟩
    rwa [show deriv primitive = w from funext fun x => (hPrimitive x).deriv]
  let f (x : ℝ) := exponentialWeight c x * primitive x
  refine ⟨f, (contDiff_exponentialWeight _).mul hSmooth, ?_, ?_⟩
  · intro x hx
    by_contra hOut
    apply hx
    suffices h : primitive x = 0 by simp [f, h]
    rcases (not_and_or.mp (show ¬(-r ≤ x ∧ x ≤ r) from hOut)) with hleft | hright
    · have hlt : x < -r := lt_of_not_ge hleft
      unfold primitive
      rw [intervalIntegral.integral_symm]
      have heq : (∫ t in x..-r, w t) = ∫ _ in x..-r, (0 : ℂ) :=
        intervalIntegral.integral_congr_Ioo_of_le hlt.le fun t ht =>
          hwzero t (fun ht' => ht.2.not_ge ht'.1)
      simp [heq]
    · have hlt : r < x := lt_of_not_ge hright
      unfold primitive
      rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr hr).trans (hr.trans hlt.le)),
        ← integral_Icc_eq_integral_Ioc]
      have hSet : (∫ t in Icc (-r) x, w t) = ∫ t, w t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
          hwzero t fun ht' => ht ⟨ht'.1, ht'.2.trans hlt.le⟩
      exact hSet.trans hMoment
  · intro x
    have hD := ((hasDerivAt_exponentialWeight c x).mul (hPrimitive x)).deriv
    change deriv f x = c * exponentialWeight c x * primitive x + exponentialWeight c x * w x at hD
    have hcancel : exponentialWeight c x * exponentialWeight (-c) x = 1 := by
      simp only [exponentialWeight, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [hD]
    simp only [w, f, mul_assoc, add_sub_cancel_left]
    rw [← mul_assoc, hcancel, one_mul]

private theorem weighted_integrable {W f : ℝ → ℂ} (hW : Continuous W)
    (hf : Continuous f) (hs : HasCompactSupport f) : Integrable (fun x => W x * f x) :=
  (hW.mul hf).integrable_of_hasCompactSupport hs.mul_left

private theorem integral_weight_mul_deriv {W f : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, W x * deriv f x) = -∫ x, deriv W x * f x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hW.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
    (weighted_integrable hW.continuous (contDiff_infty_iff_deriv.mp hf).2.continuous hs.deriv)
    (weighted_integrable (contDiff_infty_iff_deriv.mp hW).2.continuous hf.continuous hs)
    (weighted_integrable hW.continuous hf.continuous hs)

private theorem profileLaplace_firstOrder {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (c z : ℂ) :
    profileLaplace (fun x => deriv f x - c * f x) z = -(z + c) * profileLaplace f z := by
  have hW := contDiff_exponentialWeight z
  have hi := weighted_integrable hW.continuous hf.continuous hs
  have hiD := weighted_integrable hW.continuous
    (contDiff_infty_iff_deriv.mp hf).2.continuous hs.deriv
  have hD (x : ℝ) : deriv (exponentialWeight z) x = z * exponentialWeight z x :=
    (hasDerivAt_exponentialWeight z x).deriv
  calc
    _ = (∫ x, exponentialWeight z x * deriv f x) - c * profileLaplace f z := by
      simp only [profileLaplace, mul_sub, mul_left_comm (exponentialWeight z _) c _]
      rw [integral_sub hiD (hi.const_mul c), integral_const_mul]
    _ = _ := by
      rw [integral_weight_mul_deriv hW hf hs]
      simp only [hD, mul_assoc, integral_const_mul, profileLaplace]
      ring

private theorem integral_comp_neg_real (f : ℝ → ℂ) : (∫ x, f (-x)) = ∫ x, f x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding f

private theorem profileLaplace_reflect (f : ℝ → ℂ) (z : ℂ) :
    profileLaplace (fun x => f (-x)) z = profileLaplace f (-z) := by
  rw [profileLaplace, profileLaplace,
    ← integral_comp_neg_real (fun x => exponentialWeight (-z) x * f x)]
  simp only [exponentialWeight, Complex.ofReal_neg, neg_mul_neg]

private theorem profileLaplace_neg_of_even {f : ℝ → ℂ} (hf : ∀ x, f (-x) = f x) (z : ℂ) :
    profileLaplace f (-z) = profileLaplace f z := by
  rw [← profileLaplace_reflect]
  simp only [hf]

private theorem transform_eq_profileLaplace (α : CasimirMultiplier) (z : ℂ) :
    α.transform z = profileLaplace α.profile (z ^ (1 / 2 : ℂ)) := by
  simp only [CasimirMultiplier.transform, profileLaplace, exponentialWeight, mul_comm]

private theorem square_cpow_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_mul_ofNat, show (1 / 2 : ℂ) * 2 = 1 by norm_num, Complex.cpow_one]

/-- The factor `z - w` can be removed from the transform while preserving the profile radius. -/
theorem casimirProfileDivision : CasimirProfileDivisionStatement := by
  intro α w hα
  let c : ℂ := w ^ (1 / 2 : ℂ)
  have hc : c ^ 2 = w := square_cpow_half w
  have hMoment : profileLaplace α.profile c = 0 := (transform_eq_profileLaplace α w).symm.trans hα
  have hMomentNeg : profileLaplace α.profile (-c) = 0 :=
    (profileLaplace_neg_of_even α.profile_neg c).trans hMoment
  obtain ⟨v, hv, hsv, hV⟩ := exists_compact_profile_primitive α.radius_nonneg α.contDiff_profile
    α.support_profile_subset c hMomentNeg
  have hFirst (z : ℂ) : profileLaplace α.profile z = -(z + c) * profileLaplace v z := by
    rw [← profileLaplace_firstOrder hv (compact_of_support_in_interval hsv) c z]
    exact congrArg (fun f => profileLaplace f z) (funext hV).symm
  have hVmoment : profileLaplace v c = 0 := by
    by_cases h0 : c = 0
    · have hOdd : (∫ x : ℝ, (x : ℂ) * α.profile x) = 0 := by
        have he := integral_comp_neg_real (fun x : ℝ => (x : ℂ) * α.profile x)
        simp only [Complex.ofReal_neg, α.profile_neg, neg_mul, integral_neg] at he
        linear_combination (-1 / 2 : ℂ) * he
      have hDv : deriv v = α.profile := funext fun x => by simpa [h0] using hV x
      have hW : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      have hDweight : deriv (fun x : ℝ => (x : ℂ)) = fun _ => 1 := by
        funext x
        change deriv (⇑Complex.ofRealCLM) x = 1
        exact (Complex.ofRealCLM.hasDerivAt (x := x)).deriv
      have he := integral_weight_mul_deriv hW hv (compact_of_support_in_interval hsv)
      rw [hDv, hDweight, hOdd] at he
      simp only [one_mul, zero_eq_neg] at he
      simpa only [profileLaplace, exponentialWeight, h0, zero_mul, Complex.exp_zero, one_mul] using he
    · have he := (hFirst c).symm.trans hMoment
      exact (mul_eq_zero.mp he).resolve_left (by simpa [← two_mul] using h0)
  obtain ⟨u, hu, hsu, hU⟩ := exists_compact_profile_primitive α.radius_nonneg hv hsv (-c)
    (by simpa using hVmoment)
  have hSecond (z : ℂ) : profileLaplace v z = -(z - c) * profileLaplace u z := by
    rw [sub_eq_add_neg, ← profileLaplace_firstOrder hu (compact_of_support_in_interval hsu) (-c) z]
    exact congrArg (fun f => profileLaplace f z) (funext hU).symm
  have hFactor (z : ℂ) : profileLaplace α.profile z = (z ^ 2 - w) * profileLaplace u z := by
    rw [hFirst, hSecond, ← hc]
    ring
  let β : CasimirMultiplier :=
    { profile := fun x => (u x + u (-x)) / 2
      radius := α.radius
      radius_nonneg := α.radius_nonneg
      contDiff_profile := (hu.add (hu.comp contDiff_id.neg)).div_const _
      profile_neg := fun x => by rw [neg_neg, add_comm]
      support_profile_subset := by
        intro x hx
        by_contra hOut
        apply hx
        have hnOut : -x ∉ Icc (-α.radius) α.radius := fun h =>
          hOut ⟨by linarith [h.2], by linarith [h.1]⟩
        have h1 : u x = 0 := notMem_support.mp (fun h => hOut (hsu h))
        have h2 : u (-x) = 0 := notMem_support.mp (fun h => hnOut (hsu h))
        simp only [h1, h2, add_zero, zero_div] }
  have hAverage (z : ℂ) : profileLaplace β.profile z =
      (profileLaplace u z + profileLaplace u (-z)) / 2 := by
    let W := exponentialWeight z
    have hC := (contDiff_exponentialWeight z).continuous
    have hcomp := compact_of_support_in_interval hsu
    have h1 := weighted_integrable hC hu.continuous hcomp
    have h2 := weighted_integrable hC (hu.continuous.comp continuous_neg)
      (hcomp.comp_homeomorph (Homeomorph.neg ℝ))
    rw [← profileLaplace_reflect, profileLaplace, profileLaplace, profileLaplace]
    change (∫ x, W x * ((u x + u (-x)) / 2)) =
      ((∫ x, W x * u x) + (∫ x, W x * u (-x))) / 2
    simp only [mul_div_assoc', mul_add, integral_div]
    exact congrArg (fun t : ℂ => t / 2) (integral_add h1 h2)
  refine ⟨β, rfl, fun z => ?_⟩
  rw [transform_eq_profileLaplace α, transform_eq_profileLaplace β, hAverage]
  let a := z ^ (1 / 2 : ℂ)
  change profileLaplace α.profile a = (z - w) * ((profileLaplace u a + profileLaplace u (-a)) / 2)
  have ha : a ^ 2 = z := square_cpow_half z
  have hp := hFactor a
  have hn := hFactor (-a)
  rw [profileLaplace_neg_of_even α.profile_neg, neg_sq, ha] at hn
  rw [ha] at hp
  rw [← mul_div_assoc, mul_add, ← hp, ← hn]
  ring

end Langlands.RealReductive
