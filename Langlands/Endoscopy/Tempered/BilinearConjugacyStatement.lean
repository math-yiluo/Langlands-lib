import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Isometric conjugacy of skew-adjoint matrices -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix

universe u v

/-- Over an algebraically closed field of characteristic zero, a linear
conjugator of infinitesimal isometries can be replaced by an isometry. -/
def BilinearConjugacyStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {J A B : Matrix ι ι K},
    IsUnit J → (Jᵀ = J ∨ Jᵀ = -J) →
    Aᵀ * J + J * A = 0 → Bᵀ * J + J * B = 0 →
    ∀ U : Matrix ι ι K, IsUnit U → U * A = B * U →
    ∃ Q : Matrix ι ι K, IsUnit Q ∧ Qᵀ * J * Q = J ∧ Q * A = B * Q

end Langlands.Endoscopy.Tempered
