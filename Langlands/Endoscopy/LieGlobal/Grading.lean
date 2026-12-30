import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # A rational eigenvalue in the centralizer of a semisimple element -/

noncomputable section

namespace Langlands.Endoscopy.LieGlobal

universe u v

/-- If a semisimple element lies in the nonnegative part of an integral
grading with some positive weight, its centralizer contains an element
acting by a positive integer on a nonzero vector. -/
def GradingStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {L : Type v} [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] (H X : L),
    (LieAlgebra.ad k L X).IsSemisimple →
    X ∈ ⨆ n : ℕ, (LieAlgebra.ad k L H).eigenspace (n : k) →
    (∃ n : ℕ, 0 < n ∧ (LieAlgebra.ad k L H).HasEigenvalue (n : k)) →
    ∃ (Y : L) (n : ℕ), ⁅X, Y⁆ = 0 ∧ 0 < n ∧
      (LieAlgebra.ad k L Y).HasEigenvalue (n : k)

end Langlands.Endoscopy.LieGlobal
