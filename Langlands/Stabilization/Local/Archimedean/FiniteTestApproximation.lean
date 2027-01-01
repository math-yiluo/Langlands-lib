import Langlands.Stabilization.Local.Archimedean.LaplacianIntegration
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Approximation of finitely differentiable auxiliary tests on a regular chart -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- Smooth approximation through order `a` with supports in a common
compact subset of a prescribed open neighborhood of the support. -/
def FiniteTestApproximationStatement : Prop :=
  ∀ {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}, IsOpen s →
    ∀ (a : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ), FiniteOrderTest s a φ →
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ s ∧ ∀ ε : ℝ, 0 < ε →
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ K ∧
      ∀ j ≤ a, ∀ x, dist (iteratedFDeriv ℝ j ψ x) (iteratedFDeriv ℝ j φ x) ≤ ε

end Langlands.Stabilization.Local.Archimedean
