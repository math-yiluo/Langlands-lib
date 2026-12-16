import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Basis.Defs

/-! # A homogeneous basis over a graded subalgebra -/

set_option autoImplicit false

universe u v w

namespace Langlands.CommutativeAlgebra

/-- A polynomial algebra finite and flat over a graded subalgebra has a homogeneous
module basis over that subalgebra. The coordinates on the polynomial algebra are explicit. -/
def GradedFiniteFlatFreeStatement : Prop :=
  ∀ (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] (σ : Type w)
    (e : S ≃ₐ[k] MvPolynomial σ k) (A : Subalgebra k S),
    (∀ (a : A) (d : ℕ), e.symm (MvPolynomial.homogeneousComponent d (e a.val)) ∈ A) →
    Module.Finite A S → Module.Flat A S →
    ∃ (n : ℕ) (b : Module.Basis (Fin n) A S), ∀ i, ∃ d, (e (b i)).IsHomogeneous d

end Langlands.CommutativeAlgebra
