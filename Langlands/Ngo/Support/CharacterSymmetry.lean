import Langlands.Ngo.Support.SameCharacterSupport

/-! # Equivariant reflection and symmetry in a fixed character -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

/-- The geometric isomorphisms needed from equivariant relative hard
Lefschetz after trivializing the Tate twists. Only the lower half of the
perverse degrees is tested. -/
def EquivariantReflection (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    {Γ : Type v} [CommGroup Γ] (A : Db ℓ X) (s d : ℕ)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ X h n).obj A)) : Prop :=
  ∀ n : ℤ, n < (s : ℤ) + d →
    let m := 2 * ((s : ℤ) + d) - n
    ∃ e : (perverseCohomology ℓ X h n).obj A ≅ (perverseCohomology ℓ X h m).obj A,
      ∀ g, (ρ n g).asHom ≫ e.hom = e.hom ≫ (ρ m g).asHom

/-- Equivariant reflection of the full perverse degrees induces symmetry
of each geometric realization of the same character. -/
def CharacterSymmetryStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] (h : HasMiddleCut ℓ S.left 0)
    (Γ : Type v) [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A B : Db ℓ S.left) (s d : ℕ)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    EquivariantReflection ℓ h A s d ρ → CharacterRealization ℓ S h κ A B d ρ τ →
      SectorSymmetry ℓ h B s d

end Langlands.Ngo.Support
