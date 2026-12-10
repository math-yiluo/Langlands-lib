import Langlands.Group.GL.HeadTailBlocks
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSplit
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalNormalizedRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

/-! # The refinement into the leading segment and the tail -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} (n k : Fin (m + 2) → ℕ)
  (q : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1))))

/-- The first whole segment and the aggregate of the remaining segments. -/
abbrev leadingCoarseShape : BlockShape (∑ i, (k i + 1) * (n i + 1)) :=
  (segmentBlockShape n k).headTailShape (k := m) rfl

/-- Within the second block, the fine tail data are ordered by `q`. -/
def leadingRefinement : BlockRefinement (leadingCoarseShape n k) :=
  Fin.cases (motive := fun i => BlockShape ((leadingCoarseShape n k).size i))
    (segmentRefinement n k (0 : Fin (m + 2)))
    (fun _ => permutedShape (segmentShape (fun i : Fin (m + 1) => n i.succ)
      (fun i : Fin (m + 1) => k i.succ)) q⁻¹)

variable {F : Type} [RCLike F] (π : ∀ i, Block F (n i + 1)) (μ : Fin (m + 2) → ℂ)

/-- The repeating first segment and the reordered tail in the two outer blocks. -/
def leadingInnerBlocks : ∀ i, Blocks F (leadingRefinement n k q i) := by
  refine Fin.cases (motive := fun i => Blocks F (leadingRefinement n k q i)) ?_ ?_
  · change Fin (k 0 + 1) → Block F (n 0 + 1)
    exact fun _ => π 0
  · intro j
    let tailShape := segmentShape (fun i : Fin (m + 1) => n i.succ) (fun i => k i.succ)
    change Blocks F (permutedShape tailShape q⁻¹)
    exact permutedBlocks (B := tailShape) q⁻¹
      (segmentBlocks (n := fun i : Fin (m + 1) => n i.succ) (fun i => k i.succ) (fun i => π i.succ))

/-- The full exponents are carried by the inner data, with zero coarse parameter. -/
def leadingInnerParameter : ∀ i, Fin (leadingRefinement n k q i).length → ℂ :=
  Fin.cases (motive := fun i => Fin (leadingRefinement n k q i).length → ℂ)
    (fun j => (((k 0 : ℝ) / 2 - (j.val : ℝ) : ℝ) : ℂ) + μ 0)
    (fun _ j => segmentParameter (fun i : Fin (m + 1) => k i.succ) (fun i => μ i.succ) (q j))

/-- Reverse the first segment and send the tail to the reversed segment order. -/
def leadingInnerReversal : ∀ i, Equiv.Perm (Fin (leadingRefinement n k q i).length) :=
  Fin.cases (motive := fun i => Equiv.Perm (Fin (leadingRefinement n k q i).length))
    Fin.revPerm (fun _ => segmentReversal (fun i : Fin (m + 1) => k i.succ) * q)

/-- The tail reordering extended by the identity on the first segment. -/
def leadingTailOrder : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  (leadingSegmentPositions k).permCongr ((1 : Equiv.Perm (Fin (k 0 + 1))).sumCongr q)

private theorem leadingTailOrder_inl (j : Fin (k 0 + 1)) :
    leadingTailOrder k q (leadingSegmentPositions k (.inl j)) = leadingSegmentPositions k (.inl j) := by
  rw [leadingTailOrder, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem leadingTailOrder_inr (j : Fin (∑ i : Fin (m + 1), (k i.succ + 1))) :
    leadingTailOrder k q (leadingSegmentPositions k (.inr j)) =
      leadingSegmentPositions k (.inr (q j)) := by
  rw [leadingTailOrder, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem leadingFlattenLength :
    ((leadingCoarseShape n k).flatten (leadingRefinement n k q)).length = ∑ i, (k i + 1) := by
  change (∑ i : Fin 2, (leadingRefinement n k q i).length) = _
  rw [Fin.sum_univ_two]
  change (k 0 + 1) + (∑ i : Fin (m + 1), (k i.succ + 1)) = _
  exact (Fin.sum_univ_succ (fun i : Fin (m + 2) => k i + 1)).symm

private def leadingFlattenLabel :
    (Σ i : Fin 2, Fin (leadingRefinement n k q i).length) ≃ Fin (∑ i, (k i + 1)) :=
  ((leadingCoarseShape n k).flattenBlockEquiv (leadingRefinement n k q)).trans
    (finCongr (leadingFlattenLength n k q))

private theorem leadingFlattenLabel_zero (j : Fin (k 0 + 1)) :
    leadingFlattenLabel n k q ⟨0, j⟩ = leadingSegmentPositions k (.inl j) := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := fun i : Fin 2 => (leadingRefinement n k q i).length)
    ⟨0, j⟩).val = j.val
  simp

private theorem leadingFlattenLabel_one (j : Fin (∑ i : Fin (m + 1), (k i.succ + 1))) :
    leadingFlattenLabel n k q ⟨1, j⟩ = leadingSegmentPositions k (.inr j) := by
  apply Fin.ext
  rfl

private theorem leadingTailLabel_segment (j : Fin (∑ i : Fin (m + 1), (k i.succ + 1))) :
    ((segmentPosition k).symm (leadingTailOrder k q (leadingFlattenLabel n k q ⟨1, j⟩))).1 =
      ((segmentPosition (k ∘ Fin.succ)).symm (q j)).1.succ := by
  obtain ⟨⟨i, a⟩, ha⟩ := (segmentPosition (k ∘ Fin.succ)).surjective (q j)
  rw [leadingFlattenLabel_one n k q j, leadingTailOrder_inr k q j, ← ha,
    leadingSegmentPositions_inr k i a]
  simp only [Equiv.symm_apply_apply]

set_option maxHeartbeats 4400000 in
/-- Flattening the two inner sources recovers the fine segment datum in the tail order. -/
theorem leadingFlattenedData :
    let C := leadingCoarseShape n k
    let R := leadingRefinement n k q
    let p := leadingTailOrder k q
    let t := segmentParameter k μ
    C.flatten R = permutedShape (segmentShape n k) p⁻¹ ∧
      HEq (flattenedBlocks (B := C) (S := R) (leadingInnerBlocks n k q π))
        (permutedBlocks (B := segmentShape n k) p⁻¹ (segmentBlocks (n := n) k π)) ∧
        HEq (complexRefinedParameter C R (leadingInnerParameter n k q μ) 0)
          (permutedParameter (B := segmentShape n k) p⁻¹ t) := by
  intro C R p t
  let e := C.flattenBlockEquiv R
  let e' := leadingFlattenLabel n k q
  let D := segmentShape n k
  let δ := leadingInnerBlocks n k q π
  let v := leadingInnerParameter n k q μ
  have hblock (x : Σ i : Fin 2, Fin (R i).length) :
      HEq (δ x.1 x.2) (segmentBlocks k π (p (e' x))) := by
    obtain ⟨i, j⟩ := x
    fin_cases i
    · change HEq (π 0) (π ((segmentPosition k).symm (p (e' ⟨0, j⟩))).1)
      rw [show e' ⟨0, j⟩ = _ from leadingFlattenLabel_zero n k q j,
        leadingTailOrder_inl, leadingSegmentPositions_inl, Equiv.symm_apply_apply]
    · change HEq (π ((segmentPosition (k ∘ Fin.succ)).symm (q j)).1.succ)
        (π ((segmentPosition k).symm (p (e' ⟨1, j⟩))).1)
      rw [leadingTailLabel_segment n k q j]
  have hsize (x : Σ i : Fin 2, Fin (R i).length) :
      (R x.1).size x.2 = D.size (p (e' x)) := by
    obtain ⟨i, j⟩ := x
    fin_cases i
    · change n 0 + 1 = n ((segmentPosition k).symm (p (e' ⟨0, j⟩))).1 + 1
      rw [show e' ⟨0, j⟩ = _ from leadingFlattenLabel_zero n k q j,
        leadingTailOrder_inl, leadingSegmentPositions_inl, Equiv.symm_apply_apply]
    · change n ((segmentPosition (k ∘ Fin.succ)).symm (q j)).1.succ + 1 =
        n ((segmentPosition k).symm (p (e' ⟨1, j⟩))).1 + 1
      rw [leadingTailLabel_segment n k q j]
  have hparam (x : Σ i : Fin 2, Fin (R i).length) : v x.1 x.2 = t (p (e' x)) := by
    obtain ⟨i, j⟩ := x
    fin_cases i
    · change _ = segmentParameter k μ (p (e' ⟨0, j⟩))
      rw [show e' ⟨0, j⟩ = _ from leadingFlattenLabel_zero n k q j,
        leadingTailOrder_inl, leadingSegmentPositions_inl, segmentParameter_position]
      rfl
    · change segmentParameter (fun i : Fin (m + 1) => k i.succ) (fun i => μ i.succ) (q j) =
        segmentParameter k μ (p (e' ⟨1, j⟩))
      rw [show e' ⟨1, j⟩ = _ from leadingFlattenLabel_one n k q j,
        leadingTailOrder_inr, segmentParameter_leadingTail]
      rfl
  obtain ⟨_, hshape, hblocks, hparams⟩ := inducingData_heq_of_labels
    (B := C.flatten R) (B' := permutedShape D p⁻¹)
    (π := flattenedBlocks (B := C) (S := R) δ) (π' := permutedBlocks (B := D) p⁻¹ (segmentBlocks (n := n) k π))
    (s := complexRefinedParameter C R v 0) (s' := permutedParameter (B := D) p⁻¹ t)
    e e' (fun _ => rfl) (fun x => (C.flatten_size_flattenBlockEquiv R x).trans (hsize x))
    (fun x => by
      change HEq ((fun y : Σ i : Fin 2, Fin (R i).length => δ y.1 y.2) (e.symm (e x))) _
      rw [Equiv.symm_apply_apply]
      exact hblock x)
    (fun x => by
      change 0 + v (e.symm (e x)).1 (e.symm (e x)).2 = t (p (e' x))
      rw [Equiv.symm_apply_apply, zero_add]
      exact hparam x)
  exact ⟨eq_of_heq hshape, hblocks, hparams⟩

set_option maxHeartbeats 1900000 in
/-- Flattening the two inner reversals gives the residual composite in fine coordinates. -/
theorem leadingInternalPermutation :
    HEq (internalRefinementPermutation (leadingCoarseShape n k) (leadingRefinement n k q)
      (leadingInnerReversal n k q)) (segmentReversal k * leadingTailOrder k q) := by
  have hmul : segmentReversal k * leadingTailOrder k q = (leadingSegmentPositions k).permCongr
      (Fin.revPerm.sumCongr (segmentReversal (fun i : Fin (m + 1) => k i.succ) * q)) := by
    rw [segmentReversal_leadingSplit, leadingTailOrder, ← Equiv.permCongr_mul,
      Equiv.Perm.sumCongr_mul, mul_one]
    rfl
  apply finPermutation_heq_of_val (leadingFlattenLength n k q)
  intro j
  obtain ⟨⟨i, l⟩, rfl⟩ :=
    ((leadingCoarseShape n k).flattenBlockEquiv (leadingRefinement n k q)).surjective j
  rw [internalRefinementPermutation_apply, hmul]
  change (leadingFlattenLabel n k q ⟨i, leadingInnerReversal n k q i l⟩).val =
    ((leadingSegmentPositions k).permCongr
      (Fin.revPerm.sumCongr (segmentReversal (fun i : Fin (m + 1) => k i.succ) * q))
      (leadingFlattenLabel n k q ⟨i, l⟩)).val
  fin_cases i
  · change (leadingFlattenLabel n k q ⟨0, Fin.revPerm l⟩).val =
      ((leadingSegmentPositions k).permCongr _ (leadingFlattenLabel n k q ⟨0, l⟩)).val
    rw [leadingFlattenLabel_zero, leadingFlattenLabel_zero, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    rfl
  · change (leadingFlattenLabel n k q
      ⟨1, (segmentReversal (fun i : Fin (m + 1) => k i.succ) * q) l⟩).val =
      ((leadingSegmentPositions k).permCongr _ (leadingFlattenLabel n k q ⟨1, l⟩)).val
    rw [leadingFlattenLabel_one, leadingFlattenLabel_one, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    rfl

/-- Leading and tail refinements preserve the source data and the two inner permutations. -/
def DiscreteSeriesLeadingRefinementStatement : Prop :=
  ∀ (m : ℕ) (n k : Fin (m + 2) → ℕ)
    (q : Equiv.Perm (Fin (∑ i : Fin (m + 1), (k i.succ + 1)))),
    HEq (internalRefinementPermutation (leadingCoarseShape n k) (leadingRefinement n k q)
      (leadingInnerReversal n k q)) (segmentReversal k * leadingTailOrder k q)

theorem discreteSeriesLeadingRefinement : DiscreteSeriesLeadingRefinementStatement :=
  fun _ n k q => leadingInternalPermutation n k q

end Langlands.NormalizedIntertwining.Archimedean
