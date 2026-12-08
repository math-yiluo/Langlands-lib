import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-! # The reversed segment data as a refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} (n k : Fin m → ℕ)
  (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))

/-- The fine shape after restoring the segment order and reversing each segment. -/
abbrev reversedSegmentShape : BlockShape (∑ i, (k i + 1) * (n i + 1)) :=
  permutedShape (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
    (segmentReversal k)

/-- The fine inducing blocks in the restored and reversed order. -/
abbrev reversedSegmentBlocks {F : Type} [RCLike F] (π : ∀ i, Block F (n i + 1)) :
    Blocks F (reversedSegmentShape n k w') :=
  permutedBlocks (segmentReversal k)
    (permutedBlocks w' (permutedBlocks w'⁻¹ (segmentBlocks k π)))

private theorem reversedSegmentOwner (j : Fin (∑ i, (k i + 1))) :
    ((segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ j)))).1 =
      ((segmentPosition k).symm j).1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  rw [inv_inv]
  change ((segmentPosition k).symm
    (w' (w'.symm ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩))))).1 = _
  rw [Equiv.apply_symm_apply, segmentReversal_symm, segmentReversal_position,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem reversedSegmentShape_size (j : Fin (∑ i, (k i + 1))) :
    (reversedSegmentShape n k w').size j = (segmentShape n k).size j := by
  change n ((segmentPosition k).symm
    ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ j)))).1 + 1 =
    n ((segmentPosition k).symm j).1 + 1
  rw [reversedSegmentOwner k w' j]

/-- Reversal preserves the segment ranks, so the resulting shape is the flattening of the
coarse segments. -/
theorem reversedSegmentShape_eq :
    reversedSegmentShape n k w' = (segmentBlockShape n k).flatten (segmentRefinement n k) :=
  BlockShape.ext_of_size rfl (reversedSegmentShape_size n k w')

/-- Subsequent permutation preserves the identification of the fine shapes. -/
theorem permuted_reversedSegmentShape_eq (σ : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    permutedShape (reversedSegmentShape n k w') σ = permutedShape (segmentShape n k) σ :=
  BlockShape.ext_of_size rfl fun j => reversedSegmentShape_size n k w' (σ⁻¹ j)

variable {F : Type} [RCLike F] (π : ∀ i, Block F (n i + 1))

private theorem reversedSegmentBlocks_heq_at (j : Fin (∑ i, (k i + 1))) :
    HEq (reversedSegmentBlocks n k w' π j) (segmentBlocks k π j) := by
  change HEq (π ((segmentPosition k).symm
    ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ j)))).1) (π ((segmentPosition k).symm j).1)
  rw [reversedSegmentOwner k w' j]

/-- The restored and reversed block family is the flattened family of copies. -/
theorem reversedSegmentBlocks_heq :
    HEq (reversedSegmentBlocks n k w' π) (segmentBlocks k π) := by
  refine Function.hfunext rfl fun j j' h => ?_
  cases h
  exact reversedSegmentBlocks_heq_at n k w' π j

/-- After any permutation of the fine blocks, the description by copies still gives the
same blocks and ranks. -/
theorem permuted_reversedSegmentBlocks_heq (σ : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    HEq (permutedBlocks σ (reversedSegmentBlocks n k w' π))
      (permutedBlocks σ (segmentBlocks k π)) := by
  refine Function.hfunext rfl fun j j' h => ?_
  cases h
  exact reversedSegmentBlocks_heq_at n k w' π (σ⁻¹ j)

end Langlands.NormalizedIntertwining.Archimedean
