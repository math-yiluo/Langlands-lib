import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Regular graded subalgebras below a finite polynomial ring are polynomial rings -/

universe u

namespace Langlands.CommutativeAlgebra

/-- Let `k` be a field and `A` a `k`-subalgebra of `k[X₀, …, Xₙ₋₁]` that contains every
homogeneous component of each of its elements. If `A` is a regular ring and the polynomial ring
is a finite `A`-module, then `A` is a polynomial algebra over `k` in `n` homogeneous generators of
positive degree: there are a `k`-algebra isomorphism `e : k[X₀, …, Xₙ₋₁] ≃ₐ[k] A` and degrees
`d i > 0` such that `e (X i)` is homogeneous of degree `d i`. This definition states the
assertion without proving it. -/
def GradedRegularSubalgebraPolynomialStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (A : Subalgebra k (MvPolynomial (Fin n) k)),
    (∀ (d : ℕ) (f : MvPolynomial (Fin n) k), f ∈ A → MvPolynomial.homogeneousComponent d f ∈ A) →
    IsRegularRing A →
    Module.Finite A (MvPolynomial (Fin n) k) →
    ∃ (e : MvPolynomial (Fin n) k ≃ₐ[k] A) (d : Fin n → ℕ),
      ∀ i, 0 < d i ∧ MvPolynomial.IsHomogeneous (e (MvPolynomial.X i)).val (d i)

end Langlands.CommutativeAlgebra
