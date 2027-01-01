import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Spectra of semisimple matrices with abelian Lie centralizer -/

universe u v
namespace Langlands.Endoscopy.Tempered
open _root_.Polynomial
open scoped Matrix

/-- An abelian Lie centralizer forces simple eigenvalues except for
a possible pair of zeros in even orthogonal type. -/
def CentralizerSpectrumStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K),
    Module.End.IsSemisimple (Matrix.toLin' A) →
    ((∀ B C : Matrix ι ι K, Commute B A → Commute C A → Commute B C) →
      A.charpoly.Separable) ∧
    ∀ J : Matrix ι ι K, IsUnit J → (Jᵀ = J ∨ Jᵀ = -J) → Aᵀ * J + J * A = 0 →
      (∀ B C : Matrix ι ι K, Bᵀ * J + J * B = 0 → Cᵀ * J + J * C = 0 →
        Commute B A → Commute C A → Commute B C) →
      A.charpoly.Separable ∨
        (Even (Fintype.card ι) ∧ Jᵀ ≠ -J ∧
          ∃ p : K[X], A.charpoly = X ^ 2 * p ∧ p.Separable ∧ p.eval 0 ≠ 0)

end Langlands.Endoscopy.Tempered
