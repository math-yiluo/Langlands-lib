import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Basic

/-! # Joint derivatives after multiplication by affine spectral polynomials -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.Archimedean

/-- A pointwise bound on the full jet in real coordinates, including order zero. -/
def TraceJetBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (A : ℝ) (f : V → ℂ) (p : V) : Prop :=
  ContDiffAt ℝ m f p ∧ ∀ j ≤ m, ‖iteratedFDeriv ℝ j f p‖ ≤ A

/-- In the finite sum of (9), central symbols cost polynomial growth in the
spectral variable and are constant under differentiation in the base variable. -/
def PolynomialTraceDerivativesStatement : Prop :=
  ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m r d : ℕ)
    (a : Fin d → ℂ) (L : Y →L[ℝ] (Fin d → ℂ)) (b : ℕ → Y → ℂ),
    (∀ i < r, ∃ P : MvPolynomial (Fin d) ℂ, ∀ y, b i y = MvPolynomial.eval (a + L y) P) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (x : E) (y : Y) (A : ℝ)
      (f : E × Y → ℂ) (g : ℕ → E × Y → ℂ), 0 ≤ A →
      TraceJetBound m A f (x,y) → (∀ i < r, TraceJetBound m A (g i) (x,y)) →
      let F := fun p : E × Y => f p + ∑ i ∈ Finset.range r, b i p.2 * g i p
      TraceJetBound m (C * (1 + ‖y‖) ^ N * A) F (x,y) ∧
      ∀ j ≤ m, ∀ u, iteratedFDeriv ℝ j (fun t => F (t,y)) x u =
        iteratedFDeriv ℝ j (fun t => f (t,y)) x u +
          ∑ i ∈ Finset.range r, b i y * iteratedFDeriv ℝ j (fun t => g i (t,y)) x u

end Langlands.Stabilization.Local.Archimedean
