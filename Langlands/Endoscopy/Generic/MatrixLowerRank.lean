import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Strict commutator rank for a short nilpotent in a matrix triple -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module

/-- For a raising matrix annihilated by a power strictly below the defining
size, the rank of its commutator is strictly below the regular value. -/
def MatrixLowerRankStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (x h f : Matrix ι ι F) (k : ℕ), k < Fintype.card ι → x ^ k = 0 →
    x * f - f * x = h → h * x - x * h = (2 : F) • x → h * f - f * h = -((2 : F) • f) →
    finrank F (LinearMap.range (LinearMap.mulLeft F x - LinearMap.mulRight F x)) <
      Fintype.card ι * (Fintype.card ι - 1)

end Langlands.Endoscopy.Generic
