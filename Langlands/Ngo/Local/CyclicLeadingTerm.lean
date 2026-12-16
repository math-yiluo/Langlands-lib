import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Valuations and leading coefficients for cyclic tame descent -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u v

variable {X : Type u} [AddCommGroup X]

/-- The orbit sum on the character lattice for a generator acting by `s`. -/
def cyclicSum (s : Module.End ℤ X) (n : ℕ) : Module.End ℤ X :=
  ∑ i ∈ Finset.range n, s ^ i

/-- Exponent of the root of unity in the norm of a cocharacter at a uniformizer,
written as an operator on characters. The action on the argument uses the inverse. -/
def cyclicWeight (s : Module.End ℤ X) (n : ℕ) : Module.End ℤ X :=
  -∑ i ∈ Finset.range n, i • s ^ i

/-- The two parts of the monomial norm detect cocharacters modulo the generator
relations and realize all equivariant leading terms up to an invariant constant
character trivial on the kernel of the orbit sum. -/
def CyclicLeadingTermStatement : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (s : Module.End ℤ X) (n : ℕ) [NeZero n], s ^ n = 1 →
    ∀ {K : Type v} [Field K] (ζ : Kˣ), IsPrimitiveRoot (ζ : K) n →
    let N := cyclicSum s n
    let W := cyclicWeight s n
    (∀ x, N x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z, m • x = s z - z) ∧
    (∀ (y : X →ₗ[ℤ] ℤ) x, y (N (s x)) = y (N x) ∧
      ζ ^ y (W (s x)) = ζ ^ y (N x) * ζ ^ y (W x)) ∧
    (∀ y : X →ₗ[ℤ] ℤ, ((∀ x, y (N x) = 0) ∧
      (∀ x, N x = 0 → ζ ^ y (W x) = 1)) ↔
        ∃ d : X →ₗ[ℤ] ℤ, ∀ x, y x = d (s x) - d x) ∧
    (∀ (v : X →ₗ[ℤ] ℤ) (a : Multiplicative X →* Kˣ),
      (∀ x, v (s x) = v x) → (∀ x, a (ofAdd (s x)) = ζ ^ v x * a (ofAdd x)) →
        ∃ y : X →ₗ[ℤ] ℤ, (∀ x, y (N x) = v x) ∧
          ∀ x, N x = 0 → ζ ^ y (W x) = a (ofAdd x))

end Langlands.Ngo.Local
