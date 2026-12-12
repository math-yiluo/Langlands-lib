import Langlands.BaseChange.TwistedCharacter.CyclicAlgebraFixedDescent
import Langlands.BaseChange.Unitary.UnramifiedSimilitude

/-! # Descent of the commutant of an ordered norm -/

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The action on the ambient algebra of a unit followed by the coefficient automorphism. -/
def cyclicTwistedAdjoint (τ : A ≃ₐ[F] A) (y : Aˣ) : A ≃ₐ[F] A :=
  MulSemiringAction.toAlgEquiv F A (ConjAct.toConjAct y) * τ

/-- The ordered norm is fixed by the twisted adjoint. The commutant of the
norm is obtained by extending scalars from the fixed algebra. -/
def CyclicTwistedCentralizerDescentStatement : Prop :=
  ∀ (F E A : Type*) [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] [Algebra E A] [IsScalarTower F E A]
    (σ : E ≃ₐ[F] E) (l : ℕ) (_ : IsCyclicAlgebra σ l)
    (τ : A ≃ₐ[F] A) (_ : τ ^ l = 1)
    (_ : ∀ (r : E) (x : A), τ (r • x) = σ r • τ x) (y : Aˣ),
    let α := cyclicTwistedAdjoint τ y
    let norm := orderedNorm (Units.mapEquiv τ.toMulEquiv) l y
    α norm.val = norm.val ∧
      ∃ e : E ⊗[F] adjointFixedAlgebra α ≃ₐ[E] Subalgebra.centralizer E {norm.val},
        ∀ r x, (e (r ⊗ₜ[F] x)).val = r • (x : A)

end Langlands.BaseChange.Unitary
