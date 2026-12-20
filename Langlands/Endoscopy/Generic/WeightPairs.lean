import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # A dimension bound from weight pairs -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Matrix Module

/-- A matrix image containing the elementary symmetric or alternating tensors
of weights zero and one gives a lower bound for the domain dimension. -/
def WeightPairsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] Matrix ι ι F) (ε : F) (w : ι → ℤ),
    (∀ i, ∃ j, w i + w j = 0) →
    (∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1)) →
    (∀ i j, w i + w j = 0 ∨ w i + w j = 1 →
      single i j 1 - ε • single j i 1 ∈ LinearMap.range T) →
    Fintype.card ι ≤ 2 * finrank F V ∧ (ε = -1 → Fintype.card ι < 2 * finrank F V)

end Langlands.Endoscopy.Generic
