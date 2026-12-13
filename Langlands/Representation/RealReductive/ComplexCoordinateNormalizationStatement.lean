import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

namespace Langlands.RealReductive

/-- A polynomial size family of projections and rescalings suffices to obtain
bounded real coordinates with controlled Jacobian from complex coordinates. -/
def ComplexCoordinateNormalizationStatement : Prop :=
  ∀ m B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∃ (k : ℕ) (Q : Fin k → (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℝ)),
      (k : ℝ) ≤ C * (n + 1 : ℝ) ^ m ∧
      ∀ (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℂ)) (y : Fin m → ℂ) (s : Fin m → ℝ),
        (∀ i, 0 < s i) → (∀ i, |Real.log (s i)| ≤ B * (n + 1 : ℝ)) →
        (∀ i, ‖y i‖ ≤ s i) → ∃ j, ‖Q j y‖ < 1 ∧
          ‖(Matrix.of fun i l => T (Pi.single l 1) i).det‖ ≤
            C * |LinearMap.det ((Q j).comp T)| * ∏ i, s i

end Langlands.RealReductive
