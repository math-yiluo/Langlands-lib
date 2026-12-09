import Langlands.Representation.NormalizedIntertwining.InversionCoordinateComparison
import Langlands.Representation.NormalizedIntertwining.SpehBlockPermutations

/-! Ordered-refinement coordinates for the reversed segments of the Speh diagram. -/

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section UndoSorting

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  (B : BlockShape N) (w : Equiv.Perm (Fin B.length))

/-- Sorting the fine positions and then undoing the sorting leaves their shape fixed. -/
theorem permutedShape_undoSort : permutedShape (permutedShape B w⁻¹) w = B := by
  refine BlockShape.ext_of_size rfl (fun j => ?_)
  change B.size ((w⁻¹)⁻¹ (w⁻¹ j)) = B.size j
  rw [inv_inv]
  exact congrArg B.size (w.apply_symm_apply j)

/-- The twice-permuted factor family is the original family over the same shape. -/
theorem permutedBlocks_undoSort_heq (π : Blocks.{uF, uV} T B) :
    HEq (permutedBlocks (B := permutedShape B w⁻¹) w (permutedBlocks (B := B) w⁻¹ π)) π := by
  let C := permutedShape (permutedShape B w⁻¹) w
  have align {D : BlockShape N} (h : D = B) (ρ : Blocks.{uF, uV} T D)
      (hρ : ∀ j, HEq (ρ (Fin.cast (congrArg BlockShape.length h.symm) j)) (π j)) :
      HEq ρ π := by
    subst D
    exact heq_of_eq (funext fun j => eq_of_heq (hρ j))
  apply align (D := C) (permutedShape_undoSort B w)
  intro j
  change HEq (π ((w⁻¹)⁻¹ (w⁻¹ j))) (π j)
  rw [inv_inv]
  have hj : w (w.symm j) = j := w.apply_symm_apply j
  generalize w (w.symm j) = l at hj ⊢
  cases hj
  rfl

/-- The corresponding parameter coordinates cancel without a change of exponents. -/
theorem permutedParameter_undoSort (t : Fin B.length → ℂ) :
    permutedParameter (B := permutedShape B w⁻¹) w (permutedParameter (B := B) w⁻¹ t) = t := by
  funext j
  change t ((w⁻¹)⁻¹ (w⁻¹ j)) = t j
  rw [inv_inv]
  exact congrArg t (w.apply_symm_apply j)

end UndoSorting

variable {m : ℕ} (n k : Fin m → ℕ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))

/-- The shape obtained by undoing the sorting of the segments and then
reversing the factors in each individual segment. -/
abbrev reversedSegmentShape :=
  permutedShape (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
    (segmentReversal k)

theorem reversedSegmentShape_size (a : (i : Fin m) × Fin (k i + 1)) :
    (uniformSegmentRefinement n k a.1).size a.2 =
      (reversedSegmentShape n k w').size (segmentPosition k a) := by
  obtain ⟨i, c⟩ := a
  change n i + 1 = (segmentShape n k).size
    ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩))))
  rw [inv_inv, segmentReversal_inv_segmentPosition]
  change n i + 1 = (segmentShape n k).size (w' (w'.symm _))
  rw [Equiv.apply_symm_apply]
  change n i + 1 = n ((segmentPosition k).symm (segmentPosition k ⟨i, c.rev⟩)).1 + 1
  rw [Equiv.symm_apply_apply]

/-- The reversal preserves the ordered list of ranks because every segment
has constant rank. -/
theorem reversedSegmentShape_eq :
    reversedSegmentShape n k w' = segmentShape n k := by
  refine BlockShape.ext_of_size rfl ?_
  intro j
  obtain ⟨a, rfl⟩ := (segmentPosition k).surjective j
  exact (reversedSegmentShape_size n k w' a).symm.trans
    ((segmentBlockShape n k).flatten_size_flattenBlockEquiv (uniformSegmentRefinement n k) a).symm

theorem reversedSegmentShape_index (i : Fin m) (c : Fin (k i + 1))
    (x : Fin (n i + 1)) :
    (segmentBlockShape n k).index i ((uniformSegmentRefinement n k i).index c x) =
      (reversedSegmentShape n k w').index (segmentPosition k ⟨i, c⟩)
        (Fin.cast (reversedSegmentShape_size n k w' ⟨i, c⟩) x) := by
  let B := segmentBlockShape n k
  let S := uniformSegmentRefinement n k
  calc
    _ = (B.flatten S).index (B.flattenBlockEquiv S ⟨i, c⟩)
        (Fin.cast (B.flatten_size_flattenBlockEquiv S ⟨i, c⟩).symm x) :=
      B.index_index_eq_flatten S ⟨i, c⟩ x
    _ = _ := index_eq_of_shape_eq (reversedSegmentShape_eq n k w').symm rfl rfl

/-- Moving whole segments uses the same permutation on ambient matrix
coordinates in both the coarse and the fine realization. -/
theorem reversedSegmentShape_blockPermutation (σ : Equiv.Perm (Fin m)) :
    (segmentBlockShape n k).blockPermutation σ⁻¹ =
      (reversedSegmentShape n k w').blockPermutation (segmentBlockPermutation n k σ)⁻¹ := by
  refine (blockPermutation_refinedPermutation (segmentBlockShape n k) σ
    (uniformSegmentRefinement n k)).symm.trans ?_
  have congr {N : ℕ} {B C : BlockShape N} (h : B = C)
      (σB : Equiv.Perm (Fin B.length)) (σC : Equiv.Perm (Fin C.length)) (hσ : HEq σB σC) :
      B.blockPermutation σB = C.blockPermutation σC := by
    subst C
    rw [eq_of_heq hσ]
  exact congr (reversedSegmentShape_eq n k w').symm _ _ HEq.rfl

end Langlands.NormalizedIntertwining
