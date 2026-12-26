import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Analysis.Complex.Basic

/-! # Fixed commutators on the cover in MW VII.7.4 (1) -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

universe u

/-- Geometric points of the centralizer lifted to the cover and transported
back by the chosen lift of the conjugating element. -/
def transportedCover {S G : Type u} [Group S] [Group G] (π : S →* G) (s : S)
    (I : Subgroup G) : Subgroup S :=
  I.comap ((MulAut.conj (π s)).toMonoidHom.comp π)

/-- Sufficient generation criterion to lift centralization through a
central kernel of exponent dividing `n`. -/
def generatedModuloCenter {S : Type u} [Group S] (J : Subgroup S) (n : ℕ) : Prop :=
  J ≤ Subgroup.closure (((fun t : S => t ^ n) '' (J : Set S)) ∪ (Subgroup.center S : Set S))

/-- Lift the commutator to a rational point, and compare the two values
of a character trivial on the image of the rational cover. -/
def DescentCommutatorStatement : Prop :=
  ∀ {Γ S G : Type u} [Group Γ] [Group S] [Group G]
    [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
    (π : S →* G) (I R : Subgroup G) (s : S) (n : ℕ),
    (∀ (σ : Γ) t, π (σ • t) = σ • π t) →
    (∀ a : G, a ∈ R ↔ ∀ σ : Γ, σ • a = a) →
    (Subgroup.center G).comap π ≤ Subgroup.center S →
    (∀ k ∈ π.ker, k ^ n = 1) → generatedModuloCenter (transportedCover π s I) n →
    (∀ (σ : Γ) a, a ∈ I → Commute (π s * (σ • π s)⁻¹) a) →
    (∀ (σ : Γ) t, t ∈ transportedCover π s I → Commute ((σ • s)⁻¹ * s) t) ∧
    ∀ (ω : R →* ℂˣ), (∀ c : S, (∀ σ : Γ, σ • c = c) → ∀ h : π c ∈ R, ω ⟨π c, h⟩ = 1) →
      ∀ (x : R) (t : S), t ∈ transportedCover π s I → x.val / π t ∈ Subgroup.center G →
        (∀ σ : Γ, σ • (s * t * s⁻¹ / t) = s * t * s⁻¹ / t) ∧
        π (s * t * s⁻¹ / t) = π s * x.val * (π s)⁻¹ / x.val ∧
        ∃ b : R, b.val = π s * x.val * (π s)⁻¹ ∧ ω b = ω x

end Langlands.Stabilization.Descent
