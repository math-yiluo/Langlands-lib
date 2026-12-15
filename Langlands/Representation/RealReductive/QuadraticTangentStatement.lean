import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false
namespace Langlands.RealReductive

/-- The linearizations of all inhomogeneous quadratic equations on a set. -/
def QuadraticTangent {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (x v : E) : Prop :=
  ∀ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : Module.Dual ℝ E) (c : ℝ),
    (∀ y ∈ s, B y y + l y + c = 0) → B v x + B x v + l v = 0

/-- A single finite polynomial map vanishing on a set tests every quadratic
linearization at once, uniformly in the base point. -/
def QuadraticTangentStatement (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ s : Set E, ∃ (n : ℕ) (p : E → Fin n → ℝ), HasPolynomialCoordinates p ∧
    (∀ x ∈ s, p x = 0) ∧ ∀ x v, fderiv ℝ p x v = 0 ↔ QuadraticTangent s x v

end Langlands.RealReductive
