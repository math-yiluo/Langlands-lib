import Langlands.Stabilization.Descent.DescentVanishing
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # From the parameter sum to the global descent weights -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Filter

universe u v w

/-- The empty rational fibre, the first evaluation of the transfer sum, its
Tamagawa form, and the two simplifications in VII.8.1 for one local class. -/
def DescentAverageStatement : Prop :=
  ∀ (P₀ J D : Type u) [CommGroup P₀] [Fintype P₀] [Fintype J] [Fintype D]
    (χ : P₀ →* ℂˣ) (δ : J → ℂˣ),
    (∀ j, ∃ e : P₀ ≃ J, ∀ p, δ (e p) / δ j = (χ p)⁻¹) →
    (Nonempty J → (∀ p, χ p = 1) → Nonempty D) →
    let Δ := ∑ j, (δ j : ℂ)
    (IsEmpty D → Δ = 0) ∧
    ∀ (ι G : Type u) [Group G] (ω : G →* ℂˣ)
      (E : Type w) [AddCommGroup E] [Module ℂ E] (f : E)
      (U : Finset ι → D → Type v) [∀ W d, Fintype (U W d)] [∀ W d, Nonempty (U W d)]
      (s : ∀ W d, U W d → G) (h : Finset ι → D → G)
      (g : ∀ W d, U W d → E) (δ' : ∀ W d, U W d → J → ℂˣ),
    let a := fun W d u => (ω (s W d u * h W d) : ℂ) • g W d u
    (IsEmpty J → ∀ᶠ W in atTop, descentAverage (a W) = 0) →
    (∀ᶠ W in atTop, ∀ d u,
      Δ • f = (∑ j, (δ' W d u j : ℂ)) • g W d u ∧
      ∀ j, δ' W d u j = ω (s W d u * h W d)) →
    ∀ (C c : ℝ) (τ v : D → ℝ) (r l : D → ℕ),
    let R := (Nat.card P₀ : ℝ) / Nat.card D
    (∀ d, R = C⁻¹ * τ d * (r d : ℝ)⁻¹ * l d * (v d)⁻¹) →
    (∀ d, c = (l d : ℝ)⁻¹) →
    ∀ᶠ W in atTop,
      let m := fun d => (Nat.card (U W d) : ℂ)⁻¹ • ∑ u, a W d u
      (Nonempty D → Δ • f = (R : ℂ) • descentAverage (a W)) ∧
      Δ • f = (↑(C⁻¹) : ℂ) • ∑ d, (↑(τ d * (r d : ℝ)⁻¹ * l d * (v d)⁻¹) : ℂ) • m d ∧
      (↑(C * c) : ℂ) • (Δ • f) = ∑ d, (↑(τ d * (r d : ℝ)⁻¹ * (v d)⁻¹) : ℂ) • m d

end Langlands.Stabilization.Descent
