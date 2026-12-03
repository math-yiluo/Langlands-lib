import Langlands.Analysis.RectangleResidue
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating a rectangle contour shift in additional parameters

Fubini interchanges an outer Bochner integral with each of the four oriented
edge integrals. The pole of the inner contour can depend on the outer
parameter.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open Complex MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- Joint integrability on each edge of the rectangle and the parameter measure. -/
def HasIntegrableRectangleEdges (F : X → ℂ → ℂ) (μ : Measure X) (z w : ℂ) : Prop :=
  Integrable (fun q : ℝ × X => F q.2 (q.1 + z.im * I))
    ((volume.restrict (uIoc z.re w.re)).prod μ) ∧
  Integrable (fun q : ℝ × X => F q.2 (q.1 + w.im * I))
    ((volume.restrict (uIoc z.re w.re)).prod μ) ∧
  Integrable (fun q : ℝ × X => F q.2 (w.re + q.1 * I))
    ((volume.restrict (uIoc z.im w.im)).prod μ) ∧
  Integrable (fun q : ℝ × X => F q.2 (z.re + q.1 * I))
    ((volume.restrict (uIoc z.im w.im)).prod μ)

variable {μ : Measure X} [SFinite μ]

/-- Interchange integration in a parameter `x` with the four sides of a complex rectangle. -/
theorem rectangleBoundaryIntegral_integral (z w : ℂ) (F : X → ℂ → ℂ)
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (h : HasIntegrableRectangleEdges F μ z w) :
    rectangleBoundaryIntegral (fun s => ∫ x, F x s ∂μ) z w =
      ∫ x, rectangleBoundaryIntegral (F x) z w ∂μ := by
  obtain ⟨hB, hT, hR, hL⟩ := h
  let B (x : X) := ∫ t : ℝ in z.re..w.re, F x (t + z.im * I)
  let T (x : X) := ∫ t : ℝ in z.re..w.re, F x (t + w.im * I)
  let R (x : X) := ∫ t : ℝ in z.im..w.im, F x (w.re + t * I)
  let L (x : X) := ∫ t : ℝ in z.im..w.im, F x (z.re + t * I)
  have hInt {a b : ℝ} (hab : a ≤ b) {G : ℝ × X → ℂ}
      (hG : Integrable G ((volume.restrict (uIoc a b)).prod μ)) :
      Integrable (fun x => ∫ t in a..b, G (t, x)) μ := by
    simp_rw [intervalIntegral.integral_of_le hab, ← uIoc_of_le hab]
    exact hG.swap.integral_prod_left
  have hB' : Integrable B μ := hInt hre hB
  have hT' : Integrable T μ := hInt hre hT
  have hR' : Integrable R μ := hInt him hR
  have hL' : Integrable L μ := hInt him hL
  unfold rectangleBoundaryIntegral
  rw [intervalIntegral_integral_swap hB, intervalIntegral_integral_swap hT,
    intervalIntegral_integral_swap hR, intervalIntegral_integral_swap hL]
  change ((∫ x, B x ∂μ) - (∫ x, T x ∂μ) + I * (∫ x, R x ∂μ) - I * (∫ x, L x ∂μ)) =
    ∫ x, B x - T x + I * R x - I * L x ∂μ
  have hBT : Integrable (fun x => B x - T x) μ := hB'.sub hT'
  have hBTR : Integrable (fun x => B x - T x + I * R x) μ := hBT.add (hR'.const_mul I)
  rw [integral_sub hBTR (hL'.const_mul I),
    integral_add hBT (hR'.const_mul I), integral_sub hB' hT',
    integral_const_mul, integral_const_mul]

/-- A simple-pole contour identity can be integrated over the other parameters.
The pole is allowed to vary through the rectangle subject to the
stated integrability of the four parameter-dependent edge functions. -/
theorem rectangleBoundaryIntegral_integral_div_sub (z w : ℂ) (g : X → ℂ → ℂ) (p : X → ℂ)
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hgeom : ∀ᵐ x ∂μ, (z.re < (p x).re ∧ (p x).re < w.re) ∧
      (z.im < (p x).im ∧ (p x).im < w.im))
    (hg : ∀ᵐ x ∂μ, DifferentiableOn ℂ (g x) (uIcc z.re w.re ×ℂ uIcc z.im w.im)) :
    let F (x : X) (s : ℂ) := g x s / (s - p x)
    HasIntegrableRectangleEdges F μ z w →
    rectangleBoundaryIntegral (fun s => ∫ x, F x s ∂μ) z w =
      (2 * Real.pi : ℂ) * I * ∫ x, g x (p x) ∂μ := by
  intro F h
  rw [rectangleBoundaryIntegral_integral z w F hre him h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hgeom, hg] with x hx hgx
  exact rectangleBoundaryIntegral_div_sub (g x) z w (p x) hx.1 hx.2 hgx

end Langlands.Analysis
