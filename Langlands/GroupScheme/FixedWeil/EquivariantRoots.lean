import Langlands.GroupScheme.FixedWeil

/-! # Roots of equivariant points with prescribed branch value -/

universe u v

namespace Langlands.GroupScheme.FixedWeil

/-- On a finite algebra with transitive action on geometric points, an equivariant
character has a unique equivariant root lifting a given stabilizer-invariant
root at one point, provided the exponent is invertible. -/
def EquivariantRootsStatement : Prop :=
  ∀ {K C X : Type u} [Field K] [IsAlgClosed K] [CommRing C] [Algebra K C]
    [Module.Finite K C] [AddCommGroup X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : C →ₐ[K] K),
    (∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z)) →
    ∀ (n : ℕ), (n : K) ≠ 0 →
    ∀ (Q : Multiplicative X →* Cˣ) (χ : Multiplicative X →* Kˣ),
    (∀ w x, (Q (.ofAdd (τ w x)) : C) = ρ w (Q (.ofAdd x))) →
    (∀ w, (∀ z, p (ρ w z) = p z) → ∀ x, χ (.ofAdd (τ w x)) = χ (.ofAdd x)) →
    (∀ x, (χ x : K) ^ n = p (Q x)) →
    ∃! T : Multiplicative X →* Cˣ, T ^ n = Q ∧
      (∀ w x, (T (.ofAdd (τ w x)) : C) = ρ w (T (.ofAdd x))) ∧
      ∀ x, p (T x) = χ x

end Langlands.GroupScheme.FixedWeil
