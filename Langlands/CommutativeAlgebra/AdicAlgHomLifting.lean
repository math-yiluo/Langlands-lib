import Langlands.CommutativeAlgebra.DvrIntegralDiagonal
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Projective

/-! # Lifting homomorphisms using a separability tensor with denominators -/

namespace Langlands.CommutativeAlgebra

/-- For `n > d`, a map modulo `t ^ (n + d)` lifts uniquely with prescribed
reduction modulo `t ^ n`, provided `t` acts injectively on the complete target. -/
def AdicAlgHomLiftingStatement : Prop :=
  ∀ (R A C : Type*) [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    [Module.Projective R A] (t : R) (d n : ℕ), HasIntegralDiagonal R A t d → d < n →
    IsLeftRegular (algebraMap R C t) →
    let I := Ideal.span {algebraMap R C t}
    IsAdicComplete I C → ∀ f : A →ₐ[R] C ⧸ I ^ (n + d),
      ∃! g : A →ₐ[R] C, ∀ x,
        Ideal.Quotient.mk (I ^ n) (g x) = Ideal.Quotient.factorPow I (Nat.le_add_right n d) (f x)

end Langlands.CommutativeAlgebra
