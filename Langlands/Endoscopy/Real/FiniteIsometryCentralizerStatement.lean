import Langlands.LinearAlgebra.EpsilonHermitian.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Finite centralizers in bilinear isometry groups -/

namespace Langlands.Endoscopy.Real

universe u v

/-- For symmetric or alternating forms, finiteness of the isometry centralizer
forces the skew-adjoint commutant to vanish and the centralizer to have exponent
dividing two. The field involution is trivial. -/
def FiniteIsometryCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ε : ℤˣ}
    (B : EpsilonHermitianForm (_root_.RingInvo.id F) ε V) (S : Set B.isometryGroup),
    Finite (Subgroup.centralizer S) →
      (∀ X : V →ₗ[F] V, (∀ x y, B (X x) y + B x (X y) = 0) →
        (∀ s ∈ S, ∀ v, X (s.val v) = s.val (X v)) → X = 0) ∧
      (∀ g : Subgroup.centralizer S, g ^ 2 = 1) ∧
      IsMulCommutative (Subgroup.centralizer S)

end Langlands.Endoscopy.Real
