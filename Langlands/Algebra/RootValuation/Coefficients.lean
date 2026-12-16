import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Coefficients of twisted Cartan arcs and bounds on integral root orders -/

noncomputable section

namespace Langlands.RootValuation

open Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Coefficients of degree `j` fixed by the combined action of `w` and parameter rotation. -/
def weightSpace (w : V ≃ₗ[k] V) (ζ : k) (j : ℕ) : Submodule k V :=
  LinearMap.ker (ζ ^ j • w.toLinearMap - LinearMap.id)

/-- Rank lost on taking fixed points of the monodromy generator. -/
def conductor (w : V ≃ₗ[k] V) : ℕ :=
  finrank k V - finrank k (weightSpace w 1 0)

/-- The space of coefficients compatible with the lower bounds `m` on root orders. -/
def lowerSpace (α : I → V →ₗ[k] k) (w : V ≃ₗ[k] V) (ζ : k) (m : I → ℕ) (j : ℕ) :
    Submodule k V :=
  weightSpace w ζ j ⊓ ⨅ i, ⨅ (_ : j < m i), LinearMap.ker (α i)

/-- Power series in the tame parameter with values in the twisted Cartan. -/
def twistedArcs (w : V ≃ₗ[k] V) (ζ : k) : Set (ℕ → V) :=
  {u | ∀ j, u j ∈ weightSpace w ζ j}

/-- Exact finite orders in the extension parameter. A root vanishing identically is excluded. -/
def cartanStratum (α : I → V →ₗ[k] k) (w : V ≃ₗ[k] V) (ζ : k) (m : I → ℕ) :
    Set (ℕ → V) :=
  {u | u ∈ twistedArcs w ζ ∧ ∀ i, (∀ j < m i, α i (u j) = 0) ∧ α i (u (m i)) ≠ 0}

/-- Total number of independent linear vanishing conditions through degree `L - 1`. -/
def linearCost (α : I → V →ₗ[k] k) (w : V ≃ₗ[k] V) (ζ : k) (m : I → ℕ) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, (finrank k (weightSpace w ζ j) - finrank k (lowerSpace α w ζ m j))

/-- A common level in the base parameter for local defects at most `B` in rank `n`. -/
def uniformLevel (n B : ℕ) : ℕ := 2 * (B + n) + 1

/-- The coefficient test, stability under truncation, and strict cost for nonzero orders.
The cutoff `L` counts coefficients in the extension parameter. -/
def CartanCoefficientsStatement : Prop :=
  ∀ (k V I : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (α : I → V →ₗ[k] k) (w : V ≃ₗ[k] V) (ζ : k) (m : I → ℕ)
    (L : ℕ), (∀ i, m i < L) →
    (∀ u : ℕ → V, u ∈ cartanStratum α w ζ m ↔
      (∀ j, u j ∈ lowerSpace α w ζ m j) ∧ ∀ i, α i (u (m i)) ≠ 0) ∧
    (∀ u ∈ twistedArcs w ζ, ∀ v ∈ twistedArcs w ζ, (∀ j < L, u j = v j) →
      (u ∈ cartanStratum α w ζ m ↔ v ∈ cartanStratum α w ζ m)) ∧
    (∀ L' ≥ L, linearCost α w ζ m L' = linearCost α w ζ m L) ∧
    ((cartanStratum α w ζ m).Nonempty → (∃ i, 0 < m i) →
      1 ≤ conductor w + linearCost α w ζ m L)

/-- The labels satisfying the local dimension identity with defect at most `B`.
The root orders have been multiplied by the order of `w`. -/
def boundedLabels (I : Type*) [Fintype I] {W : Type*} [Group W]
    (ρ : W →* (V ≃ₗ[k] V)) (B : ℕ) : Set (W × (I → ℕ)) :=
  {p | ∃ δ ≤ B, ∑ i, p.2 i = orderOf p.1 * (2 * δ + conductor (ρ p.1))}

/-- Finiteness before passing to orbits, an explicit simultaneous jet level, and the
extra unit after adding the Jacobian order `δ + conductor (ρ w)` to the linear cost. -/
def BoundedLabelsStatement : Prop :=
  ∀ (k V I W : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I] [Group W] [Finite W] (ρ : W →* (V ≃ₗ[k] V)) (B : ℕ),
    (boundedLabels I ρ B).Finite ∧
    ∀ (w : W) (m : I → ℕ) (δ : ℕ), δ ≤ B →
      ∑ i, m i = orderOf w * (2 * δ + conductor (ρ w)) →
      let N := uniformLevel (finrank k V) B
      2 * (δ + conductor (ρ w)) < N ∧
      (∀ i, m i < orderOf w * N) ∧
      ∀ (α : I → V →ₗ[k] k) (ζ : k), (cartanStratum α (ρ w) ζ m).Nonempty →
        0 < δ → δ + 1 ≤ linearCost α (ρ w) ζ m (orderOf w * N) + (δ + conductor (ρ w))

end Langlands.RootValuation
