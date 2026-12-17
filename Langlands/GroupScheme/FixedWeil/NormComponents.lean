import Langlands.GroupScheme.FixedWeil

/-! # The group order annihilates components of a fixed Weil restriction -/

universe u v w

open CategoryTheory

namespace Langlands.GroupScheme.FixedWeil

/-- Every quotient of field-valued equivariant characters which is constant
in families over integral affine schemes is killed by the group order. -/
def NormComponentsStatement : Prop :=
  ∀ {K C X : Type u} [Field K] [CommRing C] [Algebra K C] [Module.Finite K C]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)),
    let k := CommAlgCat.of (CommRingCat.of K) K
    ∀ {Λ : Type w} [Group Λ] (φ : points ρ τ k →* Λ),
    (∀ (A : CommAlgCat.{u} (CommRingCat.of K)) [IsDomain A]
      (f g : A ⟶ k) (z : points ρ τ A), φ (map ρ τ f z) = φ (map ρ τ g z)) →
    ∀ z, φ (z ^ Nat.card W) = 1

end Langlands.GroupScheme.FixedWeil
