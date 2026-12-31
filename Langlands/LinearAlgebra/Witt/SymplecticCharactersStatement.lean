import Langlands.LinearAlgebra.Witt.Maslov
import Langlands.LinearAlgebra.Symplectic

/-! # Abelian characters of the symplectic group -/

namespace Langlands.Witt

open Langlands.LinearMap.BilinForm (isometryGroup)

universe u v

/-- A nontrivial character can occur only for the symplectic plane over the
three-element field. It has exponent three and is detected on the pointwise
stabilizer of each Lagrangian. -/
def SymplecticCharacters : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : LinearMap.BilinForm k V), η.IsAlt → η.Nondegenerate →
    ∀ (A : Type v) [CommGroup A] (χ : isometryGroup η →* A), χ ≠ 1 →
      Module.finrank k V = 2 ∧ Nat.card k = 3 ∧ (∀ g, χ g ^ 3 = 1) ∧
      ∀ L : Submodule k V, IsLagrangian η L →
        ∃ g : isometryGroup η, (∀ x ∈ L, g.val x = x) ∧ χ g ≠ 1

theorem SymplecticCharacters.trivial (h : SymplecticCharacters.{u,v})
    {k : Type u} [Field k] [Invertible (2 : k)]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {η : LinearMap.BilinForm k V} (ha : η.IsAlt) (hn : η.Nondegenerate)
    (hne : ¬ (Module.finrank k V = 2 ∧ Nat.card k = 3))
    {A : Type v} [CommGroup A] (χ : isometryGroup η →* A) : χ = 1 := by
  by_contra hc
  obtain ⟨hd, hk, _⟩ := h k V η ha hn A χ hc
  exact hne ⟨hd, hk⟩

theorem SymplecticCharacters.trivial_of_cube (h : SymplecticCharacters.{u,v})
    {k : Type u} [Field k] [Invertible (2 : k)]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {η : LinearMap.BilinForm k V} (ha : η.IsAlt) (hn : η.Nondegenerate)
    {A : Type v} [CommGroup A] (hcube : ∀ a : A, a ^ 3 = 1 → a = 1)
    (χ : isometryGroup η →* A) : χ = 1 := by
  by_contra hc
  apply hc
  ext g
  exact hcube _ ((h k V η ha hn A χ hc).2.2.1 g)

end Langlands.Witt
