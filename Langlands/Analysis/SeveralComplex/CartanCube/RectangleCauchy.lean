import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The Cauchy integral formula on rectangles

For a function `f : ℂ → E` and two complex numbers `z`, `w`, `rectIntegral f z w` is the
integral of `f` over the boundary of the closed rectangle with opposite corners `z` and `w`,
written as the alternating sum of four interval integrals exactly as in Mathlib's
Cauchy–Goursat theorem `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.

* `rectIntegral_inv_sub`: for `u` in the open rectangle (with `z.re < w.re`, `z.im < w.im`),
  the boundary integral of `ζ ↦ (ζ - u)⁻¹` equals `2πi`;
* `rectIntegral_smul_inv_sub`: the **Cauchy integral formula** on a rectangle: if `f` takes
  values in a complete complex normed space, is continuous on the closed rectangle and complex
  differentiable on the open one, then
  `∮ (ζ - u)⁻¹ • f ζ = 2πi • f u` for every `u` in the open rectangle.

The winding computation evaluates each side by the fundamental theorem of calculus with a
branch of the logarithm (the principal branch of `log (±(ζ - u))`, chosen so that the side
stays in the slit plane); the corner terms cancel and leave
`(log D - log (-D)) - (log A - log (-A))`. Here `D` (the upper-left corner minus `u`) has
positive imaginary part, so `log D - log (-D) = iπ`, and `A = z - u` has negative imaginary
part, so `log A - log (-A) = -iπ`; the difference is `2πi`. The formula itself follows by
applying Cauchy–Goursat to the difference quotient `dslope f u`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Complex Set MeasureTheory intervalIntegral
open scoped Interval Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `f` over the boundary of the rectangle with opposite corners `z` and `w`,
in the orientation used by Mathlib's Cauchy–Goursat theorem: counterclockwise when
`z.re < w.re` and `z.im < w.im`. -/
def rectIntegral (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- The boundary of the rectangle with opposite corners `z` and `w`, as the union of its four
sides. -/
def rectBoundary (z w : ℂ) : Set ℂ :=
  ((fun x : ℝ => (x : ℂ) + z.im * I) '' [[z.re, w.re]]) ∪
    ((fun x : ℝ => (x : ℂ) + w.im * I) '' [[z.re, w.re]]) ∪
    ((fun y : ℝ => (w.re : ℂ) + y * I) '' [[z.im, w.im]]) ∪
    ((fun y : ℝ => (z.re : ℂ) + y * I) '' [[z.im, w.im]])

theorem rectBoundary_subset (z w : ℂ) : rectBoundary z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;>
    simp [mem_reProdIm, hx, left_mem_uIcc, right_mem_uIcc]

/-- A point of the open rectangle does not lie on the boundary. -/
theorem not_mem_rectBoundary {z w u : ℂ} (h1 : z.re < u.re) (h2 : u.re < w.re)
    (h3 : z.im < u.im) (h4 : u.im < w.im) : u ∉ rectBoundary z w := by
  rintro (((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩) <;> simp at *

theorem rectIntegral_congr {f g : ℂ → E} {z w : ℂ} (h : EqOn f g (rectBoundary z w)) :
    rectIntegral f z w = rectIntegral g z w := by
  have e1 : ∫ x : ℝ in z.re..w.re, f (x + z.im * I) = ∫ x : ℝ in z.re..w.re, g (x + z.im * I) :=
    integral_congr fun x hx => h (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
  have e2 : ∫ x : ℝ in z.re..w.re, f (x + w.im * I) = ∫ x : ℝ in z.re..w.re, g (x + w.im * I) :=
    integral_congr fun x hx => h (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  have e3 : ∫ y : ℝ in z.im..w.im, f (w.re + y * I) = ∫ y : ℝ in z.im..w.im, g (w.re + y * I) :=
    integral_congr fun y hy => h (Or.inl (Or.inr ⟨y, hy, rfl⟩))
  have e4 : ∫ y : ℝ in z.im..w.im, f (z.re + y * I) = ∫ y : ℝ in z.im..w.im, g (z.re + y * I) :=
    integral_congr fun y hy => h (Or.inr ⟨y, hy, rfl⟩)
  simp only [rectIntegral, e1, e2, e3, e4]

section integrable

variable {f : ℂ → E} {z w : ℂ}

omit [NormedSpace ℂ E] in
theorem intervalIntegrable_bottom (hf : ContinuousOn f (rectBoundary z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + z.im * I).continuousOn
    fun x hx => Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))).intervalIntegrable

omit [NormedSpace ℂ E] in
theorem intervalIntegrable_top (hf : ContinuousOn f (rectBoundary z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + w.im * I).continuousOn
    fun x hx => Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))).intervalIntegrable

omit [NormedSpace ℂ E] in
theorem intervalIntegrable_right (hf : ContinuousOn f (rectBoundary z w)) :
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (w.re : ℂ) + y * I).continuousOn
    fun y hy => Or.inl (Or.inr ⟨y, hy, rfl⟩)).intervalIntegrable

omit [NormedSpace ℂ E] in
theorem intervalIntegrable_left (hf : ContinuousOn f (rectBoundary z w)) :
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (z.re : ℂ) + y * I).continuousOn
    fun y hy => Or.inr ⟨y, hy, rfl⟩).intervalIntegrable

end integrable

theorem rectIntegral_sub {f g : ℂ → E} {z w : ℂ} (hf : ContinuousOn f (rectBoundary z w))
    (hg : ContinuousOn g (rectBoundary z w)) :
    rectIntegral (fun ζ => f ζ - g ζ) z w = rectIntegral f z w - rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_sub (intervalIntegrable_bottom hf) (intervalIntegrable_bottom hg),
    integral_sub (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_sub (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_sub (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  simp only [smul_sub]
  abel

theorem rectIntegral_add {f g : ℂ → E} {z w : ℂ} (hf : ContinuousOn f (rectBoundary z w))
    (hg : ContinuousOn g (rectBoundary z w)) :
    rectIntegral (fun ζ => f ζ + g ζ) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (intervalIntegrable_bottom hf) (intervalIntegrable_bottom hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  simp only [smul_add]
  abel

theorem rectIntegral_smul_const [CompleteSpace E] (f : ℂ → ℂ) (v : E) (z w : ℂ) :
    rectIntegral (fun ζ => f ζ • v) z w = rectIntegral f z w • v := by
  simp only [rectIntegral, intervalIntegral.integral_smul_const, smul_eq_mul, sub_smul, add_smul, mul_smul]

/-- The integral of `d * ((y : ℂ) * d + c)⁻¹` over `[a, b]` is a difference of principal
logarithms, provided the segment `y ↦ y * d + c` stays in the slit plane. -/
theorem integral_mul_inv_eq_log_sub {a b : ℝ} {c d : ℂ}
    (h : ∀ y ∈ [[a, b]], (y : ℂ) * d + c ∈ slitPlane) :
    ∫ y in a..b, d * ((y : ℂ) * d + c)⁻¹ = log (b * d + c) - log (a * d + c) := by
  apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => log ((y : ℂ) * d + c))
  · intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * d + c) d y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const d).add_const c
    simpa [div_eq_mul_inv] using h1.clog_real (h y hy)
  · apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_)
    exact slitPlane_ne_zero (h y hy)

/-- The winding number of a rectangle around an interior point is one:
`∮ (ζ - u)⁻¹ dζ = 2πi`. -/
theorem rectIntegral_inv_sub {z w u : ℂ} (h1 : z.re < u.re) (h2 : u.re < w.re)
    (h3 : z.im < u.im) (h4 : u.im < w.im) :
    rectIntegral (fun ζ => (ζ - u)⁻¹) z w = 2 * π * I := by
  set A : ℂ := z.re + z.im * I - u
  set B : ℂ := w.re + z.im * I - u
  set C : ℂ := w.re + w.im * I - u
  set D : ℂ := z.re + w.im * I - u
  have hbot : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - u)⁻¹ = log B - log A := by
    have := integral_mul_inv_eq_log_sub (a := z.re) (b := w.re) (d := 1) (c := z.im * I - u)
      (fun x _ => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
    simp only [one_mul, mul_one] at this
    rw [show B = (w.re : ℂ) + (z.im * I - u) by ring, show A = (z.re : ℂ) + (z.im * I - u) by ring,
      ← this]
    exact integral_congr fun x _ => by ring
  have htop : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - u)⁻¹ = log C - log D := by
    have := integral_mul_inv_eq_log_sub (a := z.re) (b := w.re) (d := 1) (c := w.im * I - u)
      (fun x _ => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
    simp only [one_mul, mul_one] at this
    rw [show C = (w.re : ℂ) + (w.im * I - u) by ring, show D = (z.re : ℂ) + (w.im * I - u) by ring,
      ← this]
    exact integral_congr fun x _ => by ring
  have hright : I • ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - u)⁻¹ = log C - log B := by
    have := integral_mul_inv_eq_log_sub (a := z.im) (b := w.im) (d := I) (c := w.re - u)
      (fun y _ => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
    rw [show C = (w.im : ℂ) * I + (w.re - u) by ring, show B = (z.im : ℂ) * I + (w.re - u) by ring,
      ← this, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun y _ => by ring
  have hleft : I • ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - u)⁻¹ = log (-D) - log (-A) := by
    have := integral_mul_inv_eq_log_sub (a := z.im) (b := w.im) (d := -I) (c := u - z.re)
      (fun y _ => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
    rw [show -D = (w.im : ℂ) * -I + (u - z.re) by ring,
      show -A = (z.im : ℂ) * -I + (u - z.re) by ring, ← this, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun y _ => ?_
    rw [show (y : ℂ) * -I + (u - z.re) = -((z.re : ℂ) + y * I - u) by ring, inv_neg]
    ring
  have hA : A.im < 0 := by simp [A]; linarith
  have hD : 0 < D.im := by simp [D]; linarith
  have key : rectIntegral (fun ζ => (ζ - u)⁻¹) z w =
      (log D - log (-D)) - (log A - log (-A)) := by
    simp only [rectIntegral]
    rw [hbot, htop, hright, hleft]
    ring
  rw [key]
  apply Complex.ext
  · simp [log_re]
  · simp only [sub_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hD,
      arg_neg_eq_arg_add_pi_of_im_neg hA]
    simp
    ring

/-- **Cauchy integral formula on a rectangle.** If `f` takes values in a complete complex normed
space `E`, is continuous on the closed rectangle with opposite corners `z` and `w` and complex
differentiable on its interior, then for every `u` in the interior,
`∮ (ζ - u)⁻¹ • f ζ dζ = 2πi • f u`. (Completeness is needed: Mathlib's Bochner integral is zero
for an incomplete target.) -/
theorem rectIntegral_smul_inv_sub [CompleteSpace E] {f : ℂ → E} {z w u : ℂ} (h1 : z.re < u.re) (h2 : u.re < w.re)
    (h3 : z.im < u.im) (h4 : u.im < w.im)
    (hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hd : DifferentiableOn ℂ f (Ioo z.re w.re ×ℂ Ioo z.im w.im)) :
    rectIntegral (fun ζ => (ζ - u)⁻¹ • f ζ) z w = (2 * π * I) • f u := by
  have hzw1 : z.re ≤ w.re := (h1.trans h2).le
  have hzw2 : z.im ≤ w.im := (h3.trans h4).le
  have hopen : IsOpen (Ioo z.re w.re ×ℂ Ioo z.im w.im) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hu : u ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hdu : DifferentiableAt ℂ f u := hd.differentiableAt (hopen.mem_nhds hu)
  -- the difference quotient
  set g : ℂ → E := dslope f u
  have hgc : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    intro x hx
    rcases eq_or_ne x u with rfl | hxu
    · exact (continuousAt_dslope_same.2 hdu).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hxu).2 (hc x hx)
  have hgd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {u},
      DifferentiableAt ℂ g x := by
    rintro x ⟨hx, hxu⟩
    rw [min_eq_left hzw1, max_eq_right hzw1, min_eq_left hzw2, max_eq_right hzw2] at hx
    exact (differentiableAt_dslope_of_ne hxu).2 (hd.differentiableAt (hopen.mem_nhds hx))
  have h0 := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g z w {u}
    (countable_singleton u) hgc hgd
  change rectIntegral g z w = 0 at h0
  have hnot := not_mem_rectBoundary h1 h2 h3 h4
  have hcb : ContinuousOn f (rectBoundary z w) := hc.mono (rectBoundary_subset z w)
  have hinv : ContinuousOn (fun ζ : ℂ => (ζ - u)⁻¹) (rectBoundary z w) :=
    ContinuousOn.inv₀ (by fun_prop) fun ζ hζ => sub_ne_zero.2 fun h => hnot (h ▸ hζ)
  have heq : EqOn g (fun ζ => (ζ - u)⁻¹ • f ζ - (ζ - u)⁻¹ • f u) (rectBoundary z w) := by
    intro ζ hζ
    have hζu : ζ ≠ u := fun h => hnot (h ▸ hζ)
    simp only [g, dslope_of_ne f hζu, slope_def_module, smul_sub]
  rw [rectIntegral_congr heq, rectIntegral_sub (f := fun ζ => (ζ - u)⁻¹ • f ζ)
    (g := fun ζ => (ζ - u)⁻¹ • f u) (hinv.smul hcb) (hinv.smul continuousOn_const),
    rectIntegral_smul_const, rectIntegral_inv_sub h1 h2 h3 h4] at h0
  exact sub_eq_zero.1 h0

end Langlands.Analysis.SeveralComplex.CartanCube
