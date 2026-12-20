import Langlands.Endoscopy.Classical.TitsProduct

/-! # Signed coordinate blocks for split central characters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General
open scoped Classical

universe u l g d

namespace CentralBlocks

variable {k : Kind} {n : ℕ}

/-- Coordinate as a function on the entire split centre lattice. -/
def coord (L : Levi k n) (i : Fin n) : L.splitCenter → ℤ := fun y => y.val i

/-- Put opposite signs on the two sets of coordinates restricted to the
same character and its negative. A coordinate vanishing identically gives zero. -/
def block (L : Levi k n) (i : Fin n) : Lattice n := fun j =>
  (if coord L j = coord L i then 1 else 0) - (if coord L j = -coord L i then 1 else 0)

end CentralBlocks

open CentralBlocks

/-- To check the split central character identity at one unit, it suffices
to check the signed block cocharacters, using their actual matrices. -/
def ClassicalCentralBlocksStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n),
    (∀ i, block L i ∈ L.splitCenter) ∧
    (∀ H : AddSubgroup (Lattice n), (∀ i, block L i ∈ H) → L.splitCenter ≤ H) ∧
    ∀ {B : Type u} [Field B] {K : Type l} [Field K] [Algebra B K]
      {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
      (h : U.Realizes L D B) (t : Bˣ) (τ : Lattice n →+ Additive ℂˣ)
      {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V),
      (∀ i : Fin n, coord L i ≠ 0 → ∃ m : D.M,
        U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom t) ∧
        ∀ v, π m v = ((τ (block L i)).toMul : ℂ) • v) →
      ∀ y : L.splitCenter, ∀ v, π (Frame.eval h y t) v = ((τ y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
