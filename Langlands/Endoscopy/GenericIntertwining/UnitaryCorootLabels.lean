import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometry
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned

/-! # The two kinds of unitary coroot fibres -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization
open SplitBC (Family size blockPos)
open EvenOrthogonal (Cuts)
open scoped Classical

namespace UnitaryBlocks

variable {r : ℕ} (L : Levi .linear r)

/-- The two copies in induction, exchanged by descent. -/
def InducedLabels (χ χ' β : Weight r) : Prop :=
  ∃ e : Bool × (↥(fiber L χ) × ↥(fiber L χ')) ≃ ↥(lines L β),
    (∀ i j, (e (false,i,j)).val = axis i.val - axis j.val) ∧
    (∀ i j, (e (true,i,j)).val = axis j.val.rev - axis i.val.rev) ∧
    ∀ a i j, (e (!a,i,j)).val = L.galois.act (e (a,i,j)).val

/-- A single square with descent transposing the two positions. -/
def AsaiLabels (χ β : Weight r) : Prop :=
  ∃ e : ↥(fiber L χ) × ↥(fiber L χ) ≃ ↥(lines L β),
    (∀ i j, (e (i,j)).val = axis i.val - axis j.val.rev) ∧
    ∀ i j, (e (j,i)).val = L.galois.act (e (i,j)).val

end UnitaryBlocks
open UnitaryBlocks

/-- The first weight in the difference can be taken on a positive general
linear interval. The second weight determines induction or the Asai square. -/
def UnitaryCorootLabelsStatement : Prop :=
  ∀ (b : Family) {n : ℕ} (c : Cuts n),
    let L := Unitary.level b c
    ∀ β ∈ positiveWeights L, β ≠ 0 ∧ β ∈ restrictedCoroots L ∧
      ∃ (k : c.ends) (a : Fin (c.width k)),
        let χ := restrict L (axis (blockPos b c k a))
        χ ∈ standardWeights L ∧ ∃ χ' ∈ standardWeights L, β = χ - χ' ∧
          (χ' ≠ -χ → InducedLabels L χ χ' β) ∧ (χ' = -χ → AsaiLabels L χ β)

end Langlands.Endoscopy.GenericIntertwining
