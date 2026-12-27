import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Isolating a label in the sum of local defects -/

set_option autoImplicit false
universe u z

namespace Langlands.Stabilization.Ordinary.Local

/-- The auxiliary factors at two places select a single label even when
one place is omitted from each product. This gives both the kernel
implication and the zero sum of proportionality constants. -/
def FibreSumIsolationStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (K : Type z) (T S : Finset V) (D : Finset K)
    (v₀ v₁ v₂ : V) (σ : K), S ⊆ T → v₀ ∈ S → v₁ ∈ T → v₂ ∈ T → v₁ ≠ v₂ → σ ∈ D →
    ∀ A B : K → V → ℂ,
      (∀ δ ∈ D, δ ≠ σ → A δ v₁ = 0 ∧ A δ v₂ = 0) →
      (∀ v ∈ T, v ≠ v₀ → A σ v ≠ 0) →
      (∑ δ ∈ D, ∑ v ∈ S, B δ v * ∏ w ∈ T.erase v, A δ w) = 0 →
      (A σ v₀ = 0 → B σ v₀ = 0) ∧
      (∀ e : V → ℂ, (∀ v ∈ S, B σ v = e v * A σ v) →
        A σ v₀ ≠ 0 → ∑ v ∈ S, e v = 0)

end Langlands.Stabilization.Ordinary.Local
