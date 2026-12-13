import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Basic.Real.Basic

/-! # Sums of squares in a number field -/

universe u

namespace Langlands

/-- An element of a number field is a sum of squares if it is positive in every real embedding. -/
def NumberFieldSumSqStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (x : F),
    (∀ σ : F →+* ℝ, 0 < σ x) → IsSumSq x

end Langlands
