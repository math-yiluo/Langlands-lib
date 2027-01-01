import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Moving powers of the Laplacian onto a finite-order test -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Functions of class `C^k` on the coordinate space, compactly supported inside `s`. -/
def FiniteOrderTest (s : Set E) (k : ℕ) (f : E → ℂ) : Prop :=
  ContDiff ℝ k f ∧ HasCompactSupport f ∧ tsupport f ⊆ s

/-- Written as a sum of second partials for use also at finite differentiability. -/
def torusLaplacian (f : E → ℂ) : E → ℂ :=
  fun x => ∑ i, euclideanPartial i (euclideanPartial i f) x

/-- Composition of constant-coefficient operators locally and the repeated
bilinear integration by parts in IX.8.7 (7). -/
def LaplacianIntegrationStatement : Prop :=
  ∀ {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))), IsOpen s →
    (∀ (g : EuclideanSpace ℝ (Fin n) → ℂ), ContDiffOn ℝ ∞ g s →
      ∀ P Q : MvPolynomial (Fin n) ℂ, Set.EqOn (constantCoefficientOperator (P * Q) g)
        (constantCoefficientOperator Q (constantCoefficientOperator P g)) s) ∧
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure]
      (k t : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ), FiniteOrderTest s (k + 2 * t) f →
      FiniteOrderTest s k (torusLaplacian^[t] f) ∧
      tsupport (torusLaplacian^[t] f) ⊆ tsupport f ∧
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℂ), ContDiffOn ℝ ∞ g s →
        (∀ P, Integrable (fun x => f x * constantCoefficientOperator P g x) μ) ∧
        (∫ x, f x * constantCoefficientOperator
          ((∑ i : Fin n, MvPolynomial.X i ^ 2) ^ t) g x ∂μ) =
          ∫ x, (torusLaplacian^[t] f) x * g x ∂μ

end Langlands.Stabilization.Local.Archimedean
