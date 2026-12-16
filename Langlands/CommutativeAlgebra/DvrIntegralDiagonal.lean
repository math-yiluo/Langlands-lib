import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Clearing the denominators of the diagonal of a generically unramified algebra -/

open scoped TensorProduct

namespace Langlands.CommutativeAlgebra

/-- A separability tensor with multiplication equal to the scalar `t ^ d`. -/
def HasIntegralDiagonal (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (t : R) (d : ℕ) : Prop :=
  ∃ e : A ⊗[R] A, (∀ x : A, ((1 : A) ⊗ₜ[R] x - x ⊗ₜ[R] (1 : A)) * e = 0) ∧
    Algebra.TensorProduct.lmul' R e = algebraMap R A (t ^ d)

/-- A finite flat algebra over a DVR with unramified generic fibre admits an
integral diagonal for some exponent of any chosen uniformizer. -/
def DvrIntegralDiagonalStatement : Prop :=
  ∀ (R K A : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Flat R A] [Algebra.FormallyUnramified K (K ⊗[R] A)]
    (t : R), Irreducible t → ∃ d : ℕ, HasIntegralDiagonal R A t d

end Langlands.CommutativeAlgebra
