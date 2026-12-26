import Langlands.TraceFormula.TwistedOrbital

/-! # Descent of integral conjugacy through a central extension -/

open Langlands.TraceFormula

namespace Langlands.Stabilization.Singular
set_option autoImplicit false

universe u v w r

/-- The image of the geometric conjugacy class on rational points upstairs.
The lift is fixed before taking the conjugacy class. -/
def projectedClass {H : Type u} [Group H] {G : Type v} [Group G]
    {D : Type w} [Group D] (π : H →* G) (ι : H →* D) (δ : H) : Set G :=
  {y | ∃ z : H, π z = y ∧ ∃ a : D, a⁻¹ * ι δ * a = ι z}

/-- Image of the centralizer of the chosen lift on rational points. -/
def projectedCentralizer {H : Type u} [Group H] {G : Type v} [Group G]
    (π : H →* G) (δ : H) : Subgroup G :=
  (twistedCentralizer (MonoidHom.id H) δ).map π

/-- The pointwise descent step of §7.1 and the factorization used in §7.3.
`v` measures translation along the central directions. -/
def HyperspecialDescentStatement : Prop :=
  ∀ {H : Type u} [Group H] {G : Type v} [Group G] {D : Type w} [Group D]
    {A : Type r} [Group A] (π : H →* G) (ι : H →* D) (v : H →* A)
    (L : Subgroup H) (K : Subgroup G) (δ : H), δ ∈ L →
    Function.Surjective π → (∀ z, π z = 1 → ∀ h, z * h = h * z) →
    L.map π = K → L ≤ v.ker → π.ker ⊓ v.ker ≤ L →
    (∀ z : H, (∃ a : D, a⁻¹ * ι δ * a = ι z) → v z = 1) →
    (∀ z ∈ L, (∃ a : D, a⁻¹ * ι δ * a = ι z) → ∃ l ∈ L, l⁻¹ * δ * l = z) →
    let I := projectedCentralizer π δ
    I ≤ twistedCentralizer (MonoidHom.id G) (π δ) ∧
    ((twistedCentralizer (MonoidHom.id H) δ) ⊓ L).map π = I ⊓ K ∧
    (∀ z : H, π z = π δ → (∃ a : D, a⁻¹ * ι δ * a = ι z) →
      ∃ l ∈ L, l⁻¹ * δ * l = z) ∧
    (∀ y ∈ projectedClass π ι δ, y ∈ K → ∃ k ∈ K, k⁻¹ * π δ * k = y) ∧
    (∀ x : G, x⁻¹ * π δ * x ∈ K ↔ ∃ i ∈ I, ∃ k ∈ K, x = i * k)

end Langlands.Stabilization.Singular
