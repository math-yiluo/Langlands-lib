import Langlands.GroupScheme.Loop.Lattice

/-! # Projectivity criterion for a bounded disc submodule -/

universe u

namespace Langlands.GroupScheme.Loop

/-- Within the bounds, the lattice condition amounts to the projectivity of
one quotient of the finite coefficient block. -/
def LatticeCriterionStatement : Prop :=
  ∀ {r N : ℕ} {A : Type u} [CommRing A] (L : DiscSubmodule r A),
    Lattice.HasBounds N L →
    (IsLattice L ↔ Module.Projective A ((Lattice.Index r N → A) ⧸ Lattice.truncate N L))

end Langlands.GroupScheme.Loop
