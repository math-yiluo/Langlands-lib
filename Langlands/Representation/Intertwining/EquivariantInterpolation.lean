import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Equivariant interpolation of a stabilizer endomorphism -/

namespace Langlands

universe uK uW uX uV

/-- Interpolation in a separating algebra of functions for a finite group action.
The linear cocycle is allowed denominators without zeros on the parameter set. -/
def EquivariantInterpolation : Prop :=
  ∀ {K : Type uK} [Field K] [CharZero K] {W : Type uW} [Group W] [Finite W]
    {X : Type uX} [MulAction W X] {V : Type uV} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (R : Subalgebra K (X → K)),
    (∀ x y : X, x ≠ y → ∃ f ∈ R, f x ≠ f y) →
    (∀ (w : W) (f : X → K), f ∈ R → (fun x => f (w • x)) ∈ R) →
    ∀ A : W → X → Module.End K V,
    (∀ x, A 1 x = 1) →
    (∀ w v x, A (w * v) x = A w (v • x) * A v x) →
    (∀ w, ∃ d ∈ R, (∀ x, d x ≠ 0) ∧
      ∀ (ℓ : V →ₗ[K] K) (z : V), (fun x => d x * ℓ (A w x z)) ∈ R) →
    ∀ (x₀ : X) (L : Module.End K V),
    (∀ w, w • x₀ = x₀ → L * A w x₀ = A w x₀ * L) →
    ∃ E : X → Module.End K V, E x₀ = L ∧
      (∀ w x, E (w • x) * A w x = A w x * E x) ∧
      ∀ (ℓ : V →ₗ[K] K) (z : V), (fun x => ℓ (E x z)) ∈ R

end Langlands
