import Batteries.Tactic.OpenPrivate
import Langlands.Automorphic.GroupSchemeCentralQuotientGrowth

/-! # Coordinates for the central quotient growth estimate -/

noncomputable section

open private basisEval basisEval_values basisMultiplication from Langlands.Automorphic.GroupSchemeCentralQuotientGrowth

local notation "coordinateEvaluation" => basisEval
local notation "coordinateEvaluationValues" => basisEval_values
local notation "coordinateMultiplication" => basisMultiplication

namespace Langlands.Automorphic.GroupSchemeFunctions

variable {R : Type*} [CommRing R] [Algebra ℂ R] {m : ℕ} (b : Module.Basis (Fin m) ℂ R)

/-- Evaluation from the values on the fixed basis. -/
def basisEval : R →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ := coordinateEvaluation b

/-- Multiplication acting on the basis values of a linear functional. -/
def basisMultiplication : R →ₗ[ℂ] Module.End ℂ (Fin m → ℂ) := coordinateMultiplication b

theorem basisEval_values (φ : R →ₗ[ℂ] ℂ) (z : R) :
    basisEval b z (fun i => φ (b i)) = φ z := coordinateEvaluationValues b φ z

export private norm_one_le_of_linearODE from Langlands.Automorphic.GroupSchemeCentralQuotientGrowth

end Langlands.Automorphic.GroupSchemeFunctions
