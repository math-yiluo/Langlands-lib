import Langlands.Analysis.RectangleResidueFamily
import Langlands.Analysis.RectangleSimplePoles

/-! # The rectangle formula with finitely many parameter-dependent poles -/

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The residue formula for finite sets of separated poles commutes with the
parameter integral under joint integrability on the four edges. Both the
poles and their cardinality may depend on the parameter. -/
theorem rectangleBoundaryIntegral_integral_div_prod_sub (z w : ℂ)
    (g : X → ℂ → ℂ) (S : X → Finset ℂ) (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hgeom : ∀ᵐ x ∂μ, ∀ p ∈ S x,
      (z.re < p.re ∧ p.re < w.re) ∧ (z.im < p.im ∧ p.im < w.im))
    (hg : ∀ᵐ x ∂μ, DifferentiableOn ℂ (g x) (uIcc z.re w.re ×ℂ uIcc z.im w.im)) :
    let F (x : X) (s : ℂ) := g x s / ∏ p ∈ S x, (s - p)
    HasIntegrableRectangleEdges F μ z w →
    rectangleBoundaryIntegral (fun s => ∫ x, F x s ∂μ) z w =
      (2 * Real.pi : ℂ) * I * ∫ x, ∑ p ∈ S x, simplePoleCoefficient (g x) (S x) p ∂μ := by
  intro F h
  rw [rectangleBoundaryIntegral_integral z w F hre him h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hgeom, hg] with x hx hgx
  exact rectangleBoundaryIntegral_div_prod_sub (S x) (g x) z w hx hgx

end Langlands.Analysis
