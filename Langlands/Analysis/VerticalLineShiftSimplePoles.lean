import Langlands.Analysis.RectangleSimplePoles
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Moving a vertical line of integration across finitely many simple poles -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Interval Topology

set_option autoImplicit false

namespace Langlands.Analysis

/-- The integral of `f` along the upward vertical line with real part `c`, in the variable
`t` of `c + t i`. -/
def verticalLineIntegral (f : ℂ → ℂ) (c : ℝ) : ℂ :=
  ∫ t : ℝ, f (c + t * I)

/-- The boundary of the rectangle with corners `b - T i` and `a + T i` for a simple-pole
quotient whose poles lie in the open strip and below height `T`. -/
private theorem rectangle_eq_residues (S : Finset ℂ) (g : ℂ → ℂ) {b a : ℝ} (hba : b ≤ a)
    (hS : ∀ p ∈ S, b < p.re ∧ p.re < a)
    (hg : DifferentiableOn ℂ g (Icc b a ×ℂ univ)) {T : ℝ} (hT : ∀ p ∈ S, |p.im| < T) :
    rectangleBoundaryIntegral (fun s => g s / ∏ p ∈ S, (s - p)) ⟨b, -T⟩ ⟨a, T⟩ =
      (2 * Real.pi : ℂ) * I * ∑ p ∈ S, simplePoleCoefficient g S p := by
  refine rectangleBoundaryIntegral_div_prod_sub S g _ _ (fun p hp => ?_) ?_
  · exact ⟨hS p hp, (abs_lt.mp (hT p hp)).1, (abs_lt.mp (hT p hp)).2⟩
  · refine hg.mono fun s hs => ?_
    refine ⟨?_, trivial⟩
    have h := hs.1
    simp only [uIcc_of_le hba] at h
    exact h

/-- **Moving a vertical line across simple poles.** Let `g` be holomorphic on the closed
strip `b ≤ Re s ≤ a` and let `f = g / ∏_{p ∈ S} (s - p)` for a finite set `S` of points in the
open strip. If `f` is integrable on the two boundary lines and its integrals over the
horizontal segments at heights `±T` tend to zero, then the difference of the two line
integrals (with `ds = i dt`) is `2πi` times the sum of the residues. -/
theorem verticalLineIntegral_sub_eq_residues (S : Finset ℂ) (g : ℂ → ℂ) {b a : ℝ}
    (hba : b ≤ a) (hS : ∀ p ∈ S, b < p.re ∧ p.re < a)
    (hg : DifferentiableOn ℂ g (Icc b a ×ℂ univ))
    (ha : Integrable fun t : ℝ => g (a + t * I) / ∏ p ∈ S, ((a + t * I : ℂ) - p))
    (hb : Integrable fun t : ℝ => g (b + t * I) / ∏ p ∈ S, ((b + t * I : ℂ) - p))
    (hbot : Tendsto (fun T : ℝ =>
      ∫ x : ℝ in b..a, g (x + (-T : ℝ) * I) / ∏ p ∈ S, ((x + (-T : ℝ) * I : ℂ) - p))
      atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ =>
      ∫ x : ℝ in b..a, g (x + T * I) / ∏ p ∈ S, ((x + T * I : ℂ) - p)) atTop (𝓝 0)) :
    I * verticalLineIntegral (fun s => g s / ∏ p ∈ S, (s - p)) a -
        I * verticalLineIntegral (fun s => g s / ∏ p ∈ S, (s - p)) b =
      (2 * Real.pi : ℂ) * I * ∑ p ∈ S, simplePoleCoefficient g S p := by
  set f : ℂ → ℂ := fun s => g s / ∏ p ∈ S, (s - p) with hf
  -- The rectangle integral as a function of the height.
  let R (T : ℝ) : ℂ := rectangleBoundaryIntegral f ⟨b, -T⟩ ⟨a, T⟩
  have hR : R = fun T : ℝ =>
      ((∫ x : ℝ in b..a, f (x + (-T : ℝ) * I)) - (∫ x : ℝ in b..a, f (x + T * I))) +
        (I * (∫ y : ℝ in (-T)..T, f (a + y * I)) - I * (∫ y : ℝ in (-T)..T, f (b + y * I))) := by
    funext T
    simp only [R, rectangleBoundaryIntegral]
    ring
  -- Its limit is the difference of the line integrals.
  have hlim : Tendsto R atTop (𝓝 ((0 - 0) +
      (I * verticalLineIntegral f a - I * verticalLineIntegral f b))) := by
    rw [hR]
    refine (hbot.sub htop).add (((intervalIntegral_tendsto_integral ha
      tendsto_neg_atTop_atBot tendsto_id).const_mul I).sub
      ((intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id).const_mul I))
  -- It is eventually the residue sum.
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, ∀ p ∈ S, |p.im| < T₀ := by
    refine ⟨∑ p ∈ S, |p.im| + 1, fun p hp => ?_⟩
    have := Finset.single_le_sum (f := fun p : ℂ => |p.im|) (fun _ _ => abs_nonneg _) hp
    linarith
  have hev : ∀ᶠ T in atTop, R T = (2 * Real.pi : ℂ) * I * ∑ p ∈ S, simplePoleCoefficient g S p := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact rectangle_eq_residues S g hba hS hg fun p hp => (hT₀ p hp).trans_le hT
  have hconst := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simpa [f] using hconst

/-- A horizontal segment integral tends to zero when the integrand is bounded on the
segment at height `h T` by a function of `T` tending to zero. -/
theorem tendsto_horizontalIntegral_zero {f : ℂ → ℂ} {b a : ℝ} (h : ℝ → ℝ) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ T in atTop, ∀ x ∈ Icc (min b a) (max b a), ‖f (x + (h T : ℝ) * I)‖ ≤ ε T) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in b..a, f (x + (h T : ℝ) * I)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hε.mul_const |a - b|)
  filter_upwards [hbound] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hT x ?_
  rw [uIoc] at hx
  exact ⟨hx.1.le, hx.2⟩

/-- **Moving vertical lines in a family.** For almost every parameter `x` the hypotheses of
`verticalLineIntegral_sub_eq_residues` hold for the numerator `g x` and the poles `S x`. If the
two line integrals are integrable in `x`, the difference of their parameter integrals is
`2πi` times the parameter integral of the residue sums. -/
theorem integral_verticalLineIntegral_sub_eq_residues {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : X → Finset ℂ) (g : X → ℂ → ℂ) {b a : ℝ}
    (hline : ∀ᵐ x ∂μ, I * verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a -
        I * verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b =
      (2 * Real.pi : ℂ) * I * ∑ p ∈ S x, simplePoleCoefficient (g x) (S x) p)
    (ha : Integrable (fun x => verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a) μ)
    (hb : Integrable (fun x => verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b) μ) :
    I * (∫ x, verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a ∂μ) -
        I * (∫ x, verticalLineIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b ∂μ) =
      (2 * Real.pi : ℂ) * I * ∫ x, ∑ p ∈ S x, simplePoleCoefficient (g x) (S x) p ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (ha.const_mul I) (hb.const_mul I),
    ← integral_const_mul]
  exact integral_congr_ae hline

end Langlands.Analysis
