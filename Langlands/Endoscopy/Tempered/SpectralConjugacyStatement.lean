import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Conjugacy for a separable spectrum or a single orthogonal double zero -/

universe u v
namespace Langlands.Endoscopy.Tempered
open Polynomial
open scoped Matrix

/-- The single double zero allowed on the regular even orthogonal locus
does not prevent diagonalizability or conjugacy in the general linear group. -/
def SpectralConjugacyStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K},
    A.charpoly = B.charpoly →
    (A.charpoly.Separable ∨
      ∃ (J : Matrix ι ι K) (p : K[X]), IsUnit J ∧ Jᵀ = J ∧
        Aᵀ * J + J * A = 0 ∧ Bᵀ * J + J * B = 0 ∧
        A.charpoly = X ^ 2 * p ∧ p.Separable ∧ p.eval 0 ≠ 0) →
    Module.End.IsSemisimple (Matrix.toLin' A) ∧
    Module.End.IsSemisimple (Matrix.toLin' B) ∧
    ∃ U : Matrix ι ι K, IsUnit U ∧ U * A = B * U

end Langlands.Endoscopy.Tempered
