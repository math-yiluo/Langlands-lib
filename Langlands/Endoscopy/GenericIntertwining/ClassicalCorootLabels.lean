import Langlands.Endoscopy.GenericIntertwining.PadicBlockWeights

/-! # Absolute labels of a classical coroot fibre -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization
open scoped Classical

namespace ArtinBlocks

/-- The absolute weights of the standard representation of the dual group
above one restriction. The zero weight occurs for the odd orthogonal dual. -/
noncomputable def standardLines {k : Kind} {n : ℕ} (L : Levi k n) (χ : Weight n) :
    Finset (Lattice n) :=
  let axes := (Finset.univ.image (axis (n := n))) ∪
    (Finset.univ.image fun i : Fin n => -axis i)
  (if k = .symplectic then insert 0 axes else axes).filter (fun a => restrict L a = χ)

end ArtinBlocks

open ArtinBlocks

/-- Every positive restricted coroot admits a mixed or signed square
labelling by the standard representation of the classical dual group. -/
def ClassicalCorootLabelsStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n), k ≠ .linear → L.Standard →
  ∀ β ∈ positiveWeights L, β ≠ 0 ∧ β ∈ restrictedCoroots L ∧
    ∃ χ ∈ standardWeights L, ∃ χ' ∈ standardWeights L,
      β = χ - χ' ∧ (∃ i, 0 < L.level i ∧ χ = restrict L (axis i)) ∧
      (χ' ≠ -χ → DifferenceLabels (standardLines L χ) (standardLines L χ') (lines L β)) ∧
      (χ' = -χ → SquareLabels (squareSign k) (standardLines L χ) (lines L β))

end Langlands.Endoscopy.GenericIntertwining
