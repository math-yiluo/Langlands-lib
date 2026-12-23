import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals
import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.Classical.SplitBCLeviStatement

/-! # Diagonal coordinates for the two unitary transfer formulas -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits CentralBlocks GLBlocks Parameter ArtinBlocks
open SplitBC (Family size Index blockPos middlePos)
open EvenOrthogonal (Cuts)

/-- Extend arbitrary middle values to the unitary torus coordinates.
The two matrix families in the first clause represent an element of the
subgroup and its conjugate. In the second clause the single matrix family
represents the square of an element outside that subgroup. -/
def UnitaryBlockTorusStatement : Prop :=
  ∀ (b : Family) {n : ℕ} (c : Cuts n) (t₀ : Index b (n - c.last) → Additive ℂˣ),
    let L := Unitary.level b c
    (∀ A B : (k : c.ends) → ComplexGL (c.width k),
      ∃ t : Lattice (size b n) →+ Additive ℂˣ,
        (∀ j, t (axis (middlePos b c j)) = t₀ j) ∧
        ∀ k : c.ends,
          IndexedDiagonal (A k) (fun j => ((t (axis (blockPos b c k j))).toMul : ℂ)) ∧
          IndexedDiagonal (B k) (fun j => ((t (-axis (blockPos b c k j).rev)).toMul : ℂ)) ∧
          ∀ i, Coordinates t (block L (blockPos b c k i)) (A k * B k)) ∧
    (∀ A : (k : c.ends) → ComplexGL (c.width k),
      ∃ t : Lattice (size b n) →+ Additive ℂˣ,
        (∀ j, t (axis (middlePos b c j)) = t₀ j) ∧
        ∀ k : c.ends,
          (∀ j, t (axis (blockPos b c k j).rev) = -t (axis (blockPos b c k j))) ∧
          IndexedDiagonal (A k) (fun j => ((t (axis (blockPos b c k j))).toMul : ℂ) ^ 2) ∧
          ∀ i, Coordinates t (block L (blockPos b c k i)) (A k))

end Langlands.Endoscopy.GenericIntertwining
