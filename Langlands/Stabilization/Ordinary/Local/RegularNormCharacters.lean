import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Algebra.Algebra.Equiv

/-! # Regular sets detected by characters on local norms -/

open Filter Topology

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w z

namespace TorusNorm

/-- The multiplicative character obtained on a cocharacter norm by pairing
its conjugates with integer exponents. -/
def monomial {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    [Fintype (E ≃ₐ[K] E)] (n : (E ≃ₐ[K] E) → ℤ) (x : Eˣ) : Eˣ :=
  ∏ σ, (Units.map σ.toRingEquiv.toMonoidHom x) ^ n σ

/-- The common complement of the character kernels in additive notation. -/
def regular {T : Type w} {Z : Type v} {ι : Type z} [AddCommGroup T] [AddCommGroup Z]
    (χ : ι → T →+ Z) : Set T := {t | ∀ i, χ i t ≠ 0}

end TorusNorm

open TorusNorm

/-- Nonzero integer exponents are detected by units arbitrarily near one.
Consequently a finite collection of characters with such restrictions cuts
out an open dense regular set stable under inversion. -/
def RegularNormCharactersStatement : Prop :=
  ∀ (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] [CharZero E]
    [TopologicalSpace K] [T1Space K] [NeBot (𝓝[≠] (0 : K))]
    [TopologicalSpace E] [T1Space E] [IsTopologicalRing E] [ContinuousInv₀ E]
    [ContinuousSMul K E] [Fintype (E ≃ₐ[K] E)],
    (∀ n : (E ≃ₐ[K] E) → ℤ, n ≠ 0 → ∀ U ∈ 𝓝 (1 : Eˣ), ∃ x ∈ U, monomial n x ≠ 1) ∧
    ∀ (T : Type w) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
      (ι : Type z) [Finite ι] (χ : ι → T →+ Additive Eˣ),
      (∀ i, Continuous (χ i)) →
      (∀ i, ∃ (f : Eˣ → T) (n : (E ≃ₐ[K] E) → ℤ),
        ContinuousAt f 1 ∧ f 1 = 0 ∧ n ≠ 0 ∧ ∀ x, χ i (f x) = Additive.ofMul (monomial n x)) →
      IsOpen (regular χ) ∧ Dense (regular χ) ∧ ∀ t ∈ regular χ, -t ∈ regular χ

end Langlands.Stabilization.Ordinary.Local
