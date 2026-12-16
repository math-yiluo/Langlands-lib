import Langlands.GroupScheme.Loop.Lattice

/-! # Exhaustion by symmetric bounds -/

universe u

namespace Langlands.GroupScheme.Loop

/-- Every lattice has a symmetric bound. Every larger integer is again a bound. -/
def LatticeBoundsStatement : Prop :=
  ∀ {r : ℕ} {A : Type u} [CommRing A] (L : Lattice r A),
    (∃ N, Lattice.Bounded N L) ∧
    ∀ {M N : ℕ}, M ≤ N → Lattice.Bounded M L → Lattice.Bounded N L

end Langlands.GroupScheme.Loop
