import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Cauchy's formula on a rectangle

The boundary integral is the sum of four oriented interval integrals. On
each side the kernel has a logarithmic primitive after rotation into the
right half-plane. The four changes of branch give the kernel integral.
Cauchy–Goursat applied to a divided difference gives the formula.
-/

open Complex Set

namespace Langlands.Analysis.SeveralComplex

/-- Counterclockwise boundary integral with real coordinates `a, b` and imaginary coordinates
`c, d`, in increasing order. -/
noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ t : ℝ in a..b, f (t + c * I)) - (∫ t : ℝ in a..b, f (t + d * I)) +
    I * (∫ t : ℝ in c..d, f (b + t * I)) - I * (∫ t : ℝ in c..d, f (a + t * I))

private theorem integral_segment_kernel (z u v k : ℂ) {a b : ℝ}
    (hk : k ≠ 0) (h : ∀ t ∈ uIcc a b, 0 < (k * ((t : ℂ) * v + u - z)).re) :
    v * (∫ t : ℝ in a..b, ((t : ℂ) * v + u - z)⁻¹) =
      log (k * ((b : ℂ) * v + u - z)) - log (k * ((a : ℂ) * v + u - z)) := by
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : (t : ℂ) * v + u - z ≠ 0 := by
    intro he
    simpa [he] using h t ht
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => log (k * ((t : ℂ) * v + u - z)))
    (f' := fun t : ℝ => v * ((t : ℂ) * v + u - z)⁻¹) (fun t ht => ?_) ?_
  · have hlin : HasDerivAt (fun x : ℂ => k * (x * v + u - z)) (k * v) (t : ℂ) := by
      simpa using
        ((((hasDerivAt_id (t : ℂ)).mul_const v).add_const u).sub_const z).const_mul k
    have hlog := (hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (h t ht)))).comp
      (h := fun x : ℂ => k * (x * v + u - z)) (t : ℂ) hlin
    have hderiv : HasDerivAt (fun x : ℝ => log (k * ((x : ℂ) * v + u - z)))
        ((k * ((t : ℂ) * v + u - z))⁻¹ * (k * v)) t := hlog.comp_ofReal
    convert hderiv using 1
    field_simp [hk, hne t ht]
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((by fun_prop :
      Continuous (fun t : ℝ => (t : ℂ) * v + u - z)).continuousOn.inv₀ hne)

private theorem log_I_mul_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    log (I * z) = log I + log z := by
  have hne : z ≠ 0 := by
    intro he
    simp [he] at hz
  have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  apply (log_mul_eq_add_log_iff I_ne_zero hne).mpr
  rw [arg_I]
  exact ⟨by linarith [Real.pi_pos, harg.1], by linarith [harg.2]⟩

/-- The boundary integral of the Cauchy kernel at an interior point of a rectangle. -/
theorem rectangleBoundaryIntegral_cauchyKernel {a b c d : ℝ} {z : ℂ}
    (hz : z ∈ Ioo a b ×ℂ Ioo c d) :
    rectangleBoundaryIntegral (fun w => (w - z)⁻¹) a b c d = 2 * Real.pi * I := by
  rcases hz with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  have hlo := integral_segment_kernel z ((c : ℂ) * I) 1 I (a := a) (b := b) I_ne_zero
    (fun t _ => by simpa [mul_re, sub_im] using hc)
  have hhi := integral_segment_kernel z ((d : ℂ) * I) 1 (-I) (a := a) (b := b)
    (neg_ne_zero.mpr I_ne_zero) (fun t _ => by simpa [mul_re, sub_im] using hd)
  have hright := integral_segment_kernel z (b : ℂ) I 1 (a := c) (b := d) one_ne_zero
    (fun t _ => by simpa [mul_re, sub_re] using hb)
  have hleft := integral_segment_kernel z (a : ℂ) I (-1) (a := c) (b := d) (by norm_num)
    (fun t _ => by simpa [mul_re, sub_re] using ha)
  have br : log (I * ((b : ℂ) + c * I - z)) =
      log I + log ((b : ℂ) + c * I - z) :=
    log_I_mul_of_re_pos (by simpa [sub_re, mul_re] using hb)
  have tr : log ((b : ℂ) + d * I - z) =
      log I + log (-I * ((b : ℂ) + d * I - z)) := by
    rw [← log_I_mul_of_re_pos (z := -I * ((b : ℂ) + d * I - z))
      (by simpa [sub_im, mul_re] using hd)]
    simp [← mul_assoc, I_mul_I]
  have tl : log (-I * ((a : ℂ) + d * I - z)) =
      log I + log (-((a : ℂ) + d * I - z)) := by
    rw [← log_I_mul_of_re_pos (z := -((a : ℂ) + d * I - z))
      (by simpa [sub_re, mul_re] using ha)]
    rw [mul_neg, neg_mul]
  have bl : log (-((a : ℂ) + c * I - z)) =
      log I + log (I * ((a : ℂ) + c * I - z)) := by
    rw [← log_I_mul_of_re_pos (z := I * ((a : ℂ) + c * I - z))
      (by simpa [sub_im, mul_re] using hc)]
    simp [← mul_assoc, I_mul_I]
  unfold rectangleBoundaryIntegral
  simp only [mul_one, one_mul] at hlo hhi
  simp only [add_comm (_ * I), one_mul] at hright
  simp only [add_comm (_ * I), neg_one_mul] at hleft
  rw [hlo, hhi, hright, hleft, br, tr, tl, bl, log_I]
  ring

/-- Cauchy's integral formula on a rectangle for a function analytic near the closed rectangle. -/
theorem rectangleBoundaryIntegral_cauchyFormula {f : ℂ → ℂ} {a b c d : ℝ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (Icc a b ×ℂ Icc c d)) (hz : z ∈ Ioo a b ×ℂ Ioo c d) :
    rectangleBoundaryIntegral (fun w => (w - z)⁻¹ * f w) a b c d =
      2 * Real.pi * I * f z := by
  have ha : a < z.re := hz.1.1
  have hb : z.re < b := hz.1.2
  have hc : c < z.im := hz.2.1
  have hd : z.im < d := hz.2.2
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hdz : DifferentiableOn ℂ (dslope f z) (Icc a b ×ℂ Icc c d) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rcases eq_or_ne w z with rfl | hne
    · obtain ⟨_, hp⟩ := hf _ hw
      exact hp.has_fpower_series_dslope_fslope.differentiableAt
    · exact (differentiableAt_dslope_of_ne hne).mpr (hf _ hw).differentiableAt
  have hzero : rectangleBoundaryIntegral (dslope f z) a b c d = 0 := by
    have hdiff : DifferentiableOn ℂ (dslope f z) (uIcc a b ×ℂ uIcc c d) := by
      rwa [uIcc_of_le hab, uIcc_of_le hcd]
    simpa only [rectangleBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope f z)
        ⟨a, c⟩ ⟨b, d⟩ hdiff
  have hseg {l r : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hmaps : MapsTo γ (uIcc l r) (Icc a b ×ℂ Icc c d))
      (hne : ∀ t ∈ uIcc l r, γ t ≠ z) :
      (∫ t in l..r, dslope f z (γ t)) =
        (∫ t in l..r, (γ t - z)⁻¹ * f (γ t)) - f z * (∫ t in l..r, (γ t - z)⁻¹) := by
    have hi : ContinuousOn (fun t => (γ t - z)⁻¹) (uIcc l r) :=
      (hγ.sub continuous_const).continuousOn.inv₀ fun t ht => sub_ne_zero.mpr (hne t ht)
    have hfi : IntervalIntegrable (fun t => (γ t - z)⁻¹ * f (γ t)) MeasureTheory.volume l r :=
      (hi.mul (hf.continuousOn.comp hγ.continuousOn hmaps)).intervalIntegrable
    have hci : IntervalIntegrable (fun t => f z * (γ t - z)⁻¹) MeasureTheory.volume l r :=
      (continuousOn_const.mul hi).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hfi hci]
    apply intervalIntegral.integral_congr
    intro t ht
    change dslope f z (γ t) = (γ t - z)⁻¹ * f (γ t) - f z * (γ t - z)⁻¹
    rw [dslope_of_ne _ (hne t ht), slope_def_module, smul_eq_mul]
    ring
  have hhor (y : ℝ) (hy : y ∈ Icc c d) (hne : y ≠ z.im) :
      (∫ t : ℝ in a..b, dslope f z (t + y * I)) =
        (∫ t : ℝ in a..b, (t + y * I - z)⁻¹ * f (t + y * I)) -
          f z * (∫ t : ℝ in a..b, (t + y * I - z)⁻¹) := by
    refine hseg (γ := fun t => (t : ℂ) + y * I) (by fun_prop) ?_ ?_
    · intro t ht
      simpa [mem_reProdIm, uIcc_of_le hab, mul_re, mul_im] using And.intro ht hy
    · intro t _ he
      exact hne (by simpa [mul_im] using congrArg Complex.im he)
  have hvert (x : ℝ) (hx : x ∈ Icc a b) (hne : x ≠ z.re) :
      (∫ t : ℝ in c..d, dslope f z (x + t * I)) =
        (∫ t : ℝ in c..d, (x + t * I - z)⁻¹ * f (x + t * I)) -
          f z * (∫ t : ℝ in c..d, (x + t * I - z)⁻¹) := by
    refine hseg (γ := fun t => (x : ℂ) + t * I) (by fun_prop) ?_ ?_
    · intro t ht
      simpa [mem_reProdIm, uIcc_of_le hcd, mul_re, mul_im] using And.intro hx ht
    · intro t _ he
      exact hne (by simpa [mul_re] using congrArg Complex.re he)
  have hk := rectangleBoundaryIntegral_cauchyKernel hz
  simp only [rectangleBoundaryIntegral, hhor c ⟨le_rfl, hcd⟩ hc.ne,
    hhor d ⟨hcd, le_rfl⟩ hd.ne', hvert b ⟨hab, le_rfl⟩ hb.ne',
    hvert a ⟨le_rfl, hab⟩ ha.ne] at hzero
  unfold rectangleBoundaryIntegral at hk ⊢
  linear_combination hzero + f z * hk

end Langlands.Analysis.SeveralComplex
