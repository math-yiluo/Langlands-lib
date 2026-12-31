import Langlands.Endoscopy.Tempered.CosetTransferStatement

/-! # Finite coset equations for families of eventual matches -/

namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis Filter
universe x y j i

/-- On any fixed linear combination, all rows at a sufficiently late level
act linearly. The threshold can depend on the combination. -/
def EventuallyLinear {X : Type x} [AddCommGroup X] [Module ℂ X] {I : Type i}
    (A : ℕ → I → X → ℂ) : Prop :=
  ∀ (a b : ℂ) (x y : X), ∀ᶠ l in atTop, ∀ i,
    A l i (a • x + b • y) = a * A l i x + b * A l i y

/-- For each source coset, use a fixed finite list of target cosets.
A finite family of comparisons must be solvable on arbitrary finite
lists of rows and levels after one threshold for the family. -/
def TailCosets {X : Type x} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {J : Type j} {I : J → Type i}
    (A : ∀ j, ℕ → I j → SchwartzBruhat X → ℂ)
    (B : ∀ j, ℕ → I j → SchwartzBruhat Y → ℂ) : Prop :=
  ∀ a : LatticeCoset X, ∃ k : ℕ, ∃ b : Fin k → LatticeCoset Y,
    ∀ S : Finset J, ∃ N : ℕ, ∀ R : Finset (Σ j : J, ℕ × I j),
      ∃ c : Fin k → ℂ, ∀ q ∈ R, q.1 ∈ S → N ≤ q.2.1 →
        A q.1 q.2.1 q.2.2 (latticeCosetTest a.L a.openL a.compactL a.center) =
          ∑ m, c m * B q.1 q.2.1 q.2.2
            (latticeCosetTest (b m).L (b m).openL (b m).compactL (b m).center)

/-- Finite coset systems characterize simultaneous matching in the tails
of all the comparisons, with a single target test. -/
def TailCosetsStatement : Prop :=
  ∀ {X : Type x} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactOpenExhaustion X] {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [CompactOpenExhaustion Y] {J : Type j} {I : J → Type i}
    (A : ∀ j, ℕ → I j → SchwartzBruhat X → ℂ)
    (B : ∀ j, ℕ → I j → SchwartzBruhat Y → ℂ),
    (∀ j, EventuallyLinear (A j)) → (∀ j, EventuallyLinear (B j)) →
    (TailCosets A B ↔ ∀ x, ∃ y, ∀ j, ∀ᶠ l in atTop, ∀ i, A j l i x = B j l i y)

end Langlands.Endoscopy.Generic
