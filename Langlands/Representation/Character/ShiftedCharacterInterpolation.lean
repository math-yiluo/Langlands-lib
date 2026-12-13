import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Character interpolation on a translate of a submonoid -/

set_option autoImplicit false

namespace Langlands.Character

/-- A linear functional on functions on the submonoid can prescribe arbitrary values on
characters restricted to its translate, provided any element can be shifted into the
submonoid by left multiplication by one of its members. -/
def ShiftedCharacterInterpolation (T : Type*) [Monoid T] (K : Type*) [Field K] : Prop :=
  ∀ C : Submonoid T, (∀ x : T, ∃ y ∈ C, y * x ∈ C) →
    ∀ (z : T) (φ : (T →* Kˣ) → K), ∃ L : (C → K) →ₗ[K] K,
      ∀ χ : T →* Kˣ, L (fun t => (χ (z * t.val) : K)) = φ χ

end Langlands.Character
