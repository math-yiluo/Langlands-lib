import Langlands.BaseChange.Unitary.SimilitudeOrdinaryStableConjugator
import Langlands.BaseChange.Unitary.SimilitudeDefiniteRealCoordinates

/-! # Conjugacy of definite real similitudes over split coefficient algebras -/

open Langlands.Shimura
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

/-- Over a product of copies of a definite real place, the multiplier and the
conjugacy class of the algebra unit determine the similitude conjugacy class. -/
def SimilitudeDefiniteConjugacy : Prop :=
  ∀ {k B : Type} [Field k] [Ring B] [Algebra k B] [Algebra k ℝ]
    [FiniteDimensional k B] (s : AlgebraInvolution k B)
    {n : ℕ}, 0 < n → ∀ e : ℝ ⊗[k] B ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ,
    (∀ x, e (s.baseChange ℝ x) = signatureAdjoint n n (e x)) →
    ∀ {R : Type} [CommRing R] [Algebra k R] {I : Type}, (R ≃ₐ[k] (I → ℝ)) →
    ∀ x y : s.Points R, (s.baseChange R).multiplier x = (s.baseChange R).multiplier y →
    IsConj ((s.baseChange R).underlyingUnit x) ((s.baseChange R).underlyingUnit y) → IsConj x y

end Langlands.BaseChange.Unitary
