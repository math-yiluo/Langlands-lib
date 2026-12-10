import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Basic

/-! # Lie homomorphisms and conjugation by exponentials -/

set_option autoImplicit false

universe u v

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A continuous Lie homomorphism of complex Banach algebras intertwines
conjugation by the exponential of an element and of its image. -/
def LieHomExponentialConjugationStatement : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (B : Type v) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : A →ₗ⁅ℂ⁆ B), Continuous f →
    ∀ X Y : A, f (NormedSpace.exp Y * X * NormedSpace.exp (-Y)) =
      NormedSpace.exp (f Y) * f X * NormedSpace.exp (-f Y)

end Langlands.Algebra
