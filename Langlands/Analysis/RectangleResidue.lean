import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The rectangle formula for a simple pole

The counterclockwise rectangle integral of a reciprocal linear factor is `2πi`.
The fundamental theorem of calculus computes it on the four edges, using the
reflected logarithm on the left edge. Subtracting the principal part leaves the
holomorphic divided slope of the numerator.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open Complex MeasureTheory Set
open scoped Interval Topology

/-- The oriented integral along the rectangle whose opposite corners are `z` and `w`.
For `z` strictly below and to the left of `w`, the orientation is counterclockwise. -/
def rectangleBoundaryIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

private theorem integral_logDerivative {a b : ℝ} {γ : ℝ → ℂ} {d : ℂ}
    (hγ : ∀ t, HasDerivAt γ d t) (hslit : ∀ t ∈ uIcc a b, γ t ∈ slitPlane) :
    (∫ t in a..b, d * (γ t)⁻¹) = log (γ b) - log (γ a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => log (γ t)) (f' := fun t => d * (γ t)⁻¹) (fun t ht => ?_) ?_
  · exact (hasDerivAt_log (hslit t ht)).scomp t (hγ t)
  · apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (ContinuousOn.inv₀ (fun t _ => (hγ t).continuousAt.continuousWithinAt) ?_)
    exact fun t ht => slitPlane_ne_zero (hslit t ht)

/-- The reciprocal kernel has counterclockwise rectangle integral `2πi` when its
singularity lies strictly inside the rectangle. -/
theorem rectangleBoundaryIntegral_inv_sub (z w p : ℂ)
    (hre : z.re < p.re ∧ p.re < w.re) (him : z.im < p.im ∧ p.im < w.im) :
    rectangleBoundaryIntegral (fun s => (s - p)⁻¹) z w = (2 * Real.pi : ℂ) * I := by
  let horizontal (y x : ℝ) : ℂ := x + y * I - p
  let vertical (x y : ℝ) : ℂ := x + y * I - p
  have hreal (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hh (y t : ℝ) : HasDerivAt (horizontal y) 1 t :=
    ((hreal t).add_const ((y : ℂ) * I)).sub_const p
  have hv (x t : ℝ) : HasDerivAt (vertical x) I t := by
    simpa [vertical] using (((hreal t).mul_const I).const_add (x : ℂ)).sub_const p
  have hslit_h (y : ℝ) (hy : y ≠ p.im) (t : ℝ) : horizontal y t ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [horizontal, Complex.sub_im, Complex.add_im] using sub_ne_zero.mpr hy
  have hslit_r (t : ℝ) : vertical w.re t ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [vertical, Complex.sub_re, Complex.add_re] using sub_pos.mpr hre.2
  have hslit_l (t : ℝ) : -(vertical z.re t) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp only [vertical, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, neg_sub]
    exact sub_pos.mpr hre.1
  have hb : (∫ x : ℝ in z.re..w.re, (horizontal z.im x)⁻¹) =
      log (horizontal z.im w.re) - log (horizontal z.im z.re) := by
    simpa only [one_mul] using integral_logDerivative (hh z.im) (fun t _ => hslit_h z.im him.1.ne t)
  have ht : (∫ x : ℝ in z.re..w.re, (horizontal w.im x)⁻¹) =
      log (horizontal w.im w.re) - log (horizontal w.im z.re) := by
    simpa only [one_mul] using integral_logDerivative (hh w.im) (fun t _ => hslit_h w.im him.2.ne' t)
  have hr : I * (∫ y : ℝ in z.im..w.im, (vertical w.re y)⁻¹) =
      log (vertical w.re w.im) - log (vertical w.re z.im) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_logDerivative (hv w.re) (fun t _ => hslit_r t)
  have hl : I * (∫ y : ℝ in z.im..w.im, (vertical z.re y)⁻¹) =
      log (-vertical z.re w.im) - log (-vertical z.re z.im) := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [inv_neg, neg_mul_neg] using
      integral_logDerivative (a := z.im) (b := w.im) (γ := fun t => -vertical z.re t)
        (fun t => (hv z.re t).neg) (fun t _ => hslit_l t)
  have hbL : (vertical z.re z.im).im < 0 := by
    simp [vertical, Complex.sub_im, sub_neg.mpr him.1]
  have htL : 0 < (vertical z.re w.im).im := by
    simp [vertical, Complex.sub_im, Complex.add_im, sub_pos.mpr him.2]
  change (∫ x : ℝ in z.re..w.re, (horizontal z.im x)⁻¹) -
      (∫ x : ℝ in z.re..w.re, (horizontal w.im x)⁻¹) +
      I * (∫ y : ℝ in z.im..w.im, (vertical w.re y)⁻¹) -
      I * (∫ y : ℝ in z.im..w.im, (vertical z.re y)⁻¹) = _
  rw [hb, ht, hr, hl]
  change log (vertical w.re z.im) - log (vertical z.re z.im) -
    (log (vertical w.re w.im) - log (vertical z.re w.im)) +
    (log (vertical w.re w.im) - log (vertical w.re z.im)) -
    (log (-vertical z.re w.im) - log (-vertical z.re z.im)) = _
  apply Complex.ext
  · simp [Complex.sub_re, Complex.add_re, Complex.log_re]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.log_im, Complex.mul_I_im,
      arg_neg_eq_arg_add_pi_of_im_neg hbL, arg_neg_eq_arg_sub_pi_of_im_pos htL,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, mul_zero]
    norm_num
    ring

private theorem integral_div_sub_eq {Q : Set ℂ} {g : ℂ → ℂ} {p : ℂ} {a b : ℝ}
    (γ : ℝ → ℂ) (hγ : Continuous γ) (hmap : MapsTo γ (uIcc a b) Q)
    (hsep : ∀ t ∈ uIcc a b, γ t ≠ p) (hG : ContinuousOn (dslope g p) Q) :
    (∫ t in a..b, g (γ t) / (γ t - p)) =
      (∫ t in a..b, dslope g p (γ t)) + g p * (∫ t in a..b, (γ t - p)⁻¹) := by
  have hS : IntervalIntegrable (fun t => dslope g p (γ t)) volume a b :=
    (hG.comp hγ.continuousOn hmap).intervalIntegrable
  have hI : ContinuousOn (fun t => (γ t - p)⁻¹) (uIcc a b) :=
    (hγ.sub continuous_const).continuousOn.inv₀ (fun t ht => sub_ne_zero.mpr (hsep t ht))
  calc
    (∫ t in a..b, g (γ t) / (γ t - p)) =
        ∫ t in a..b, (dslope g p (γ t) + g p * (γ t - p)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      change g (γ t) / (γ t - p) = dslope g p (γ t) + g p * (γ t - p)⁻¹
      rw [dslope_of_ne _ (hsep t ht), slope_def_field, div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hS (hI.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul]

/-- The residue formula for a numerator holomorphic on the closed rectangle and
a single simple denominator `s - p`, with `p` strictly inside. -/
theorem rectangleBoundaryIntegral_div_sub (g : ℂ → ℂ) (z w p : ℂ)
    (hre : z.re < p.re ∧ p.re < w.re) (him : z.im < p.im ∧ p.im < w.im)
    (hg : DifferentiableOn ℂ g (uIcc z.re w.re ×ℂ uIcc z.im w.im)) :
    rectangleBoundaryIntegral (fun s => g s / (s - p)) z w = (2 * Real.pi : ℂ) * I * g p := by
  let Q : Set ℂ := uIcc z.re w.re ×ℂ uIcc z.im w.im
  have hre' := hre.1.le.trans hre.2.le
  have him' := him.1.le.trans him.2.le
  have hpQ : Q ∈ 𝓝 p := by
    have hp : p ∈ (Ioo z.re w.re ×ℂ Ioo z.im w.im) := ⟨hre, him⟩
    refine Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hp) ?_
    intro q hq
    change q.re ∈ uIcc z.re w.re ∧ q.im ∈ uIcc z.im w.im
    rw [uIcc_of_le hre', uIcc_of_le him']
    exact ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hG := (differentiableOn_dslope hpQ).mpr hg
  have hhor (y : ℝ) (hy : y ∈ uIcc z.im w.im) (hsep : y ≠ p.im) :
      (∫ x : ℝ in z.re..w.re, g (x + y * I) / (x + y * I - p)) =
        (∫ x : ℝ in z.re..w.re, dslope g p (x + y * I)) +
          g p * (∫ x : ℝ in z.re..w.re, (x + y * I - p)⁻¹) := by
    apply integral_div_sub_eq (Q := Q) (γ := fun x : ℝ => x + y * I) (by fun_prop)
      _ _ hG.continuousOn
    · intro t ht
      change ((t : ℂ) + y * I).re ∈ uIcc z.re w.re ∧
        ((t : ℂ) + y * I).im ∈ uIcc z.im w.im
      simpa [Complex.add_re, Complex.add_im] using And.intro ht hy
    · intro t _ h
      exact hsep (by simpa [Complex.add_im] using congrArg Complex.im h)
  have hvert (x : ℝ) (hx : x ∈ uIcc z.re w.re) (hsep : x ≠ p.re) :
      (∫ y : ℝ in z.im..w.im, g (x + y * I) / (x + y * I - p)) =
        (∫ y : ℝ in z.im..w.im, dslope g p (x + y * I)) +
          g p * (∫ y : ℝ in z.im..w.im, (x + y * I - p)⁻¹) := by
    apply integral_div_sub_eq (Q := Q) (γ := fun y : ℝ => x + y * I) (by fun_prop)
      _ _ hG.continuousOn
    · intro t ht
      change ((x : ℂ) + t * I).re ∈ uIcc z.re w.re ∧
        ((x : ℂ) + t * I).im ∈ uIcc z.im w.im
      simpa [Complex.add_re, Complex.add_im] using And.intro hx ht
    · intro t _ h
      exact hsep (by simpa [Complex.add_re] using congrArg Complex.re h)
  have hzero : rectangleBoundaryIntegral (dslope g p) z w = 0 := by
    simpa [rectangleBoundaryIntegral, smul_eq_mul] using
      integral_boundary_rect_eq_zero_of_differentiableOn (dslope g p) z w hG
  calc
    _ = rectangleBoundaryIntegral (dslope g p) z w +
        g p * rectangleBoundaryIntegral (fun s => (s - p)⁻¹) z w := by
      unfold rectangleBoundaryIntegral
      rw [hhor z.im left_mem_uIcc him.1.ne, hhor w.im right_mem_uIcc him.2.ne',
        hvert w.re right_mem_uIcc hre.2.ne', hvert z.re left_mem_uIcc hre.1.ne]
      ring
    _ = _ := by rw [hzero, zero_add, rectangleBoundaryIntegral_inv_sub z w p hre him, mul_comm]

end Langlands.Analysis
