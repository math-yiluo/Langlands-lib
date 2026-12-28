import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! # Generation of generalized Whittaker vectors in a graded Lie action -/

namespace Langlands.RealReductive

universe u v

/-- A subspace stable under character-dual raising operators and containing
the Whittaker vectors of an invariant submodule contains all of its generalized
Whittaker vectors with finite weighted order. -/
def GradedWhittakerGeneration : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A : L →ₗ[ℝ] Module.End ℂ V) (ψ : L →ₗ[ℝ] ℂ) (D : L) {n : ℕ}
    (w : Fin n → ℤ) (X Y : Fin n → L) (U S : Submodule ℂ V),
    (∀ Z W, A ⁅Z, W⁆ = A Z * A W - A W * A Z) →
    Monotone w → (∀ i, 0 < w i) →
    (∀ i, ⁅D, X i⁆ = (w i : ℝ) • X i) →
    (∀ i, ⁅D, Y i⁆ = ((1 - w i : ℤ) : ℝ) • Y i) →
    (∀ k : ℤ, 0 < k → ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z →
      Z ∈ Submodule.span ℝ (X '' {i | w i = k})) →
    (∀ k : ℤ, 1 < k → ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z → ψ Z = 0) →
    (∀ i, ψ ⁅X i, Y i⁆ ≠ 0) → (∀ i j, i < j → ψ ⁅X j, Y i⁆ = 0) →
    (∀ Z, ∀ v ∈ U, A Z v ∈ U) →
    (∀ i, ∀ v ∈ S, A (Y i) v ∈ S) →
    (∀ v ∈ U, (∀ i, A (X i) v = ψ (X i) • v) → v ∈ S) →
    ∀ m : ℤ, ∀ v ∈ U, (∀ l : List (Fin n), m < (l.map w).sum →
      (l.map (fun i => A (X i) - ψ (X i) • 1)).prod v = 0) → v ∈ S

end Langlands.RealReductive
