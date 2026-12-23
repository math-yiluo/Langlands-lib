import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath
import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.Classical.SplitBCLeviStatement

/-! # Standard weights and split central cocharacters of a unitary Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks
open SplitBC (Family size Index cutLabel blockPos middlePos)
open EvenOrthogonal (Cuts)
open scoped Classical

/-- Indices of the standard representation with a given restricted weight. -/
def UnitaryBlocks.fiber {r : ℕ} (L : Levi .linear r) (χ : Weight r) : Finset (Fin r) :=
  Finset.univ.filter fun i => restrict L (axis i) = χ

open UnitaryBlocks

/-- On a unitary flag, equality of restricted coordinates is equality of
cut labels. Reversal negates each weight. The unreversed blocks parametrize
the positive fibres and their differences with the reversed blocks give
the signed cocharacters. The middle interval parametrizes the zero fibre. -/
def UnitaryBlockGeometryStatement : Prop :=
  ∀ (b : Family) {n : ℕ} (c : Cuts n),
    let L := Unitary.level b c
    let χ : Index b n → Weight (size b n) := fun i => restrict L (axis i)
    (∀ i, χ i.rev = -χ i ∧ block L i.rev = -block L i ∧
      (χ i = 0 ↔ cutLabel b c i = 0) ∧ (coord L i = 0 ↔ cutLabel b c i = 0) ∧
      ∀ j, (χ i = χ j ↔ cutLabel b c i = cutLabel b c j) ∧
        (coord L i = coord L j ↔ cutLabel b c i = cutLabel b c j)) ∧
    (∀ (k : c.ends) (i : Fin (c.width k)),
      let a := blockPos b c k i
      0 < χ a L.level ∧
      (∃ e : Fin (c.width k) ≃ ↥(fiber L (χ a)), ∀ j, (e j).val = blockPos b c k j) ∧
      block L a = ∑ j, (axis (blockPos b c k j) - axis (blockPos b c k j).rev)) ∧
    ∃ e : Index b (n - c.last) ≃ ↥(fiber L 0), ∀ j, (e j).val = middlePos b c j

end Langlands.Endoscopy.GenericIntertwining
