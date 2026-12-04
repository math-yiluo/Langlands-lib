import Langlands.Global.RankinSelberg.UnequalAnalyticHolomorphy
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Mellin continuation with two zero terms -/

noncomputable section

open MeasureTheory Set

namespace Langlands.Automorphic.DivisionZeta

open Global.RankinSelbergGlobal.UnequalAnalytic

/-- The complex exponential factor in the logarithmic scalar coordinate. -/
def mellinWeight (rate : ℝ) (s : ℂ) (t : ℝ) : ℂ := Complex.exp ((rate : ℂ) * s * (t : ℂ))

theorem continuous_mellinWeight (rate : ℝ) (s : ℂ) : Continuous (mellinWeight rate s) := by
  unfold mellinWeight
  fun_prop

theorem norm_mellinWeight (rate : ℝ) (s : ℂ) (t : ℝ) :
    ‖mellinWeight rate s t‖ = Real.exp (rate * s.re * t) := by
  simp [mellinWeight, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- Finiteness of every real exponential moment on the positive ray. -/
def HasPositiveExponentialMoments (rate : ℝ) (W : ℝ → ℂ) : Prop :=
  ∀ σ : ℝ, IntegrableOn (fun t => ‖W t‖ * Real.exp (σ * (rate * t))) (Ioi 0)

theorem positiveExponentialMoments_of_decay {W : ℝ → ℂ} (hW : Measurable W) {b : ℝ}
    (hdec : ∀ r : ℝ, b < r → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖W t‖ ≤ K * Real.exp (-(r * t)))
    (rate : ℝ) : HasPositiveExponentialMoments rate W := by
  intro σ
  let r := max b (σ * rate) + 1
  have hr : b < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have hr' : σ * rate - r < 0 := sub_neg.mpr ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨K, hK, h⟩ := hdec r hr
  refine ((integrableOn_exp_mul_Ioi hr' 0).const_mul K).mono'
    (hW.norm.mul (by fun_prop)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (K * Real.exp (-(r * t))) * Real.exp (σ * (rate * t)) :=
        mul_le_mul_of_nonneg_right (h t) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Mellin integral over the strictly positive scalar logarithms. -/
def positiveMellin (rate : ℝ) (W : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, W t * mellinWeight rate s t

theorem differentiable_positiveMellin {rate : ℝ} {W : ℝ → ℂ} (hW : Measurable W)
    (hWm : HasPositiveExponentialMoments rate W) : Differentiable ℂ (positiveMellin rate W) := by
  have hL : Continuous (fun t : ℝ => rate * t) := continuous_const.mul continuous_id
  have he : positiveMellin rate W = fun s : ℂ =>
      ∫ t : ℝ in Ioi 0, W t * Complex.exp (s * ((rate * t : ℝ) : ℂ)) := by
    funext s
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      show W t * Complex.exp ((rate : ℂ) * s * (t : ℂ)) =
        W t * Complex.exp (s * ((rate * t : ℝ) : ℂ))
      rw [Complex.ofReal_mul]
      congr 2
      ring
  rw [he]
  exact differentiable_integral_mul_cexp hW.aestronglyMeasurable hL.aestronglyMeasurable hWm

private theorem integrable_positiveMellin {rate : ℝ} {W : ℝ → ℂ} (hW : Measurable W)
    (hWm : HasPositiveExponentialMoments rate W) (s : ℂ) :
    IntegrableOn (fun t => W t * mellinWeight rate s t) (Ioi 0) := by
  refine (hWm s.re).mono' (hW.mul (continuous_mellinWeight rate s).measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul, norm_mellinWeight]
    exact le_of_eq (congrArg (fun r : ℝ => ‖W t‖ * Real.exp r) (by ring))

/-- The two positive Mellin tails and the two explicit zero-term fractions. -/
def continuedMellin (rate n : ℝ) (W V : ℝ → ℂ) (a b : ℂ) (s : ℂ) : ℂ :=
  positiveMellin rate W s + positiveMellin rate V ((n : ℂ) - s) +
    b / ((rate : ℂ) * (s - (n : ℂ))) - a / ((rate : ℂ) * s)

theorem meromorphic_continuedMellin {rate n : ℝ} {W V : ℝ → ℂ}
    (hW : Measurable W) (hV : Measurable V) (hWm : HasPositiveExponentialMoments rate W)
    (hVm : HasPositiveExponentialMoments rate V) (a b : ℂ) :
    Meromorphic (continuedMellin rate n W V a b) := by
  intro s
  have h₁ := (differentiable_positiveMellin hW hWm).analyticAt s
  have h₂ : AnalyticAt ℂ (fun z => positiveMellin rate V ((n : ℂ) - z)) s :=
    ((differentiable_positiveMellin hV hVm).comp
      ((differentiable_const (n : ℂ)).sub differentiable_id)).analyticAt s
  have h₃ : AnalyticAt ℂ (fun z : ℂ => (rate : ℂ) * (z - (n : ℂ))) s :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have h₄ : AnalyticAt ℂ (fun z : ℂ => (rate : ℂ) * z) s := analyticAt_const.mul analyticAt_id
  exact ((h₁.add h₂).meromorphicAt.add ((MeromorphicAt.const b s).div h₃.meromorphicAt)).sub
    ((MeromorphicAt.const a s).div h₄.meromorphicAt)

theorem analyticOnNhd_continuedMellin {rate n : ℝ} (hrate : 0 < rate) (hn : 0 ≤ n) {W V : ℝ → ℂ}
    (hW : Measurable W) (hV : Measurable V) (hWm : HasPositiveExponentialMoments rate W)
    (hVm : HasPositiveExponentialMoments rate V) (a b : ℂ) :
    AnalyticOnNhd ℂ (continuedMellin rate n W V a b) {s : ℂ | n < s.re} := by
  intro s hs
  have h₁ := (differentiable_positiveMellin hW hWm).analyticAt s
  have h₂ : AnalyticAt ℂ (fun z => positiveMellin rate V ((n : ℂ) - z)) s :=
    ((differentiable_positiveMellin hV hVm).comp
      ((differentiable_const (n : ℂ)).sub differentiable_id)).analyticAt s
  have h₃ : AnalyticAt ℂ (fun z : ℂ => (rate : ℂ) * (z - (n : ℂ))) s :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have h₄ : AnalyticAt ℂ (fun z : ℂ => (rate : ℂ) * z) s := analyticAt_const.mul analyticAt_id
  have hne : (rate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrate.ne'
  have hsn : s - (n : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    exact (ne_of_gt hs) (by simpa using he)
  have hs₀ : s ≠ 0 := by
    intro h
    have hh : 0 < s.re := hn.trans_lt hs
    simp [h] at hh
  exact ((h₁.add h₂).add (analyticAt_const.div h₃ (mul_ne_zero hne hsn))).sub
    (analyticAt_const.div h₄ (mul_ne_zero hne hs₀))

set_option maxHeartbeats 600000 in
/-- In a right half-plane, the continuation is the full Mellin integral by integrating
one Poisson relation on the negative ray. -/
theorem continuedMellin_eq_integral {rate n : ℝ} (hrate : 0 < rate) (hn : 0 ≤ n) {W V : ℝ → ℂ}
    (hV : Measurable V) (hVm : HasPositiveExponentialMoments rate V) (a b : ℂ)
    (hPoisson : ∀ t : ℝ, W t + a = (Real.exp (-(rate * n * t)) : ℂ) * (V (-t) + b))
    (s : ℂ) (hs : n < s.re) (hW : Integrable (fun t => W t * mellinWeight rate s t)) :
    continuedMellin rate n W V a b s = ∫ t : ℝ, W t * mellinWeight rate s t := by
  let v (t : ℝ) := V t * mellinWeight rate ((n : ℂ) - s) t
  let c : ℂ := (rate : ℂ) * (s - (n : ℂ))
  let d : ℂ := (rate : ℂ) * s
  have hc : 0 < c.re := by
    change 0 < ((rate : ℂ) * (s - (n : ℂ))).re
    simpa [Complex.mul_re, Complex.sub_re] using mul_pos hrate (sub_pos.mpr hs)
  have hd : 0 < d.re := by
    change 0 < ((rate : ℂ) * s).re
    simpa [Complex.mul_re] using mul_pos hrate (hn.trans_lt hs)
  have hv : IntegrableOn v (Ioi 0) := integrable_positiveMellin hV hVm _
  have hv' : IntegrableOn (fun t : ℝ => v (-t)) (Iic 0) := by
    have h : IntegrableOn (fun t : ℝ => v (-t)) (Iio 0) :=
      (show IntegrableOn v (Ioi (-(0 : ℝ))) by rwa [neg_zero]).comp_neg_Iio
    exact Iff.mpr integrableOn_Iic_iff_integrableOn_Iio h
  have hb : IntegrableOn (fun t : ℝ => b * Complex.exp (c * t)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hc 0).const_mul _
  have ha : IntegrableOn (fun t : ℝ => a * Complex.exp (d * t)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hd 0).const_mul _
  have he (t : ℝ) : W t * mellinWeight rate s t =
      v (-t) + b * Complex.exp (c * t) - a * Complex.exp (d * t) := by
    rw [eq_sub_of_add_eq (hPoisson t), sub_mul, Complex.ofReal_exp, mul_comm _ (V (-t) + b),
      mul_assoc, mellinWeight, ← Complex.exp_add]
    have he₁ : ((-(rate * n * t) : ℝ) : ℂ) + (rate : ℂ) * s * (t : ℂ) = c * t := by
      simp only [c, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    have he₂ : mellinWeight rate ((n : ℂ) - s) (-t) = Complex.exp (c * t) := by
      unfold mellinWeight
      rw [Complex.ofReal_neg]
      congr 1
      dsimp only [c]
      ring
    rw [he₁, add_mul]
    show V (-t) * Complex.exp (c * t) + b * Complex.exp (c * t) - a * Complex.exp (d * t) =
      V (-t) * mellinWeight rate ((n : ℂ) - s) (-t) + b * Complex.exp (c * t) -
        a * Complex.exp (d * t)
    rw [he₂]
  have hvb : IntegrableOn (fun t : ℝ => v (-t) + b * Complex.exp (c * t)) (Iic 0) := hv'.add hb
  have hi : (∫ t : ℝ in Iic 0, W t * mellinWeight rate s t) =
      positiveMellin rate V ((n : ℂ) - s) + b / c - a / d := by
    simp_rw [he]
    rw [integral_sub hvb ha, integral_add hv' hb, integral_comp_neg_Iic, neg_zero,
      integral_const_mul, integral_const_mul, integral_exp_mul_complex_Iic hc,
      integral_exp_mul_complex_Iic hd]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, one_mul]
    rfl
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hW, compl_Ioi, hi]
  unfold continuedMellin positiveMellin
  dsimp only [c, d]
  ring

/-- The single Poisson identity also gives its version with the functions and constants
exchanged. -/
theorem swap_poissonRelation {rate n : ℝ} {W V : ℝ → ℂ} {a b : ℂ}
    (h : ∀ t : ℝ, W t + a = (Real.exp (-(rate * n * t)) : ℂ) * (V (-t) + b)) (t : ℝ) :
    V t + b = (Real.exp (-(rate * n * t)) : ℂ) * (W (-t) + a) := by
  rw [h (-t), neg_neg, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -(rate * n * t) + -(rate * n * -t) = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Reflection of the two Mellin tails and exchange of the two zero terms. -/
theorem continuedMellin_reflection (rate n : ℝ) (W V : ℝ → ℂ) (a b s : ℂ) :
    continuedMellin rate n W V a b s = continuedMellin rate n V W b a ((n : ℂ) - s) := by
  unfold continuedMellin
  have h₁ : (n : ℂ) - s - (n : ℂ) = -s := by ring
  have h₂ : (rate : ℂ) * ((n : ℂ) - s) = -((rate : ℂ) * (s - (n : ℂ))) := by ring
  rw [sub_sub_cancel, h₁, h₂, mul_neg, div_neg, div_neg]
  ring

end Langlands.Automorphic.DivisionZeta
