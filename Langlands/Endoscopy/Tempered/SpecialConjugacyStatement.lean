import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Determinant-one conjugacy of infinitesimal orthogonal transformations -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix

universe u v

/-- A linear conjugacy of infinitesimal orthogonal transformations
can be made special orthogonal in odd dimension. In even dimension
use equality of the paired sums and semisimplicity in the singular case. -/
def SpecialConjugacyStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {J A B : Matrix ι ι K},
    IsUnit J → Jᵀ = J → Aᵀ * J + J * A = 0 → Bᵀ * J + J * B = 0 →
    ∀ U : Matrix ι ι K, IsUnit U → U * A = B * U →
    (Odd (Fintype.card ι) ∨
      ∃ (m : ℕ) (e : Option (Fin m) × Bool ≃ ι),
        pfaffianSum e (J * A) = pfaffianSum e (J * B) ∧
        (A.det = 0 → Module.End.IsSemisimple (Matrix.toLin' A))) →
    ∃ Q : Matrix ι ι K, Q.det = 1 ∧ Qᵀ * J * Q = J ∧ Q * A = B * Q

end Langlands.Endoscopy.Tempered
