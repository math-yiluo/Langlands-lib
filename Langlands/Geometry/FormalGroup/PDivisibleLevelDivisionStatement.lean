import Langlands.Geometry.FormalGroup.PDivisibleGroupMorphisms
import Mathlib.FieldTheory.Perfect

/-! # Division of tower morphisms vanishing at a finite level -/

open CategoryTheory

universe u

namespace Langlands.PDivisibleGroup

/-- A morphism of p-divisible groups over a perfect field of characteristic p
that vanishes on the p^n-torsion is a p^n multiple of an integral morphism. -/
def LevelDivisionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (G H : PDivisibleGroup (CommRingCat.of k) p) (f : G ⟶ H) (n : ℕ),
    f.app n = 0 → ∃ g : G ⟶ H, p ^ n • g = f

end Langlands.PDivisibleGroup
