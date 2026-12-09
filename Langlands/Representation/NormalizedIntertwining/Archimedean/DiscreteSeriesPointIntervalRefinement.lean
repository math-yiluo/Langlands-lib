import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalPermutation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedParameterTransport

/-!
# Refining a single interval with singleton spectators
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private intervalLengths sum_intervalLengths intervalPosition_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {N : ℕ} (B : BlockShape N) {start extra : ℕ}
  (h : start + (extra + 1) ≤ B.length)

include h in
private theorem intervalRefinement_length :
    (∑ i : Fin (B.length - extra), (intervalLengths start extra i + 1)) = B.length := by
  have hm : start < B.length - extra := by omega
  simpa [hm, Nat.sub_add_cancel (show extra ≤ B.length by omega)] using
    (sum_intervalLengths (m := B.length - extra) start extra le_rfl)

/-- The labels of the blocks before and after grouping. -/
def intervalRefinementLabel :
    (Σ i : Fin (B.length - extra), Fin (intervalLengths start extra i + 1)) ≃ Fin B.length :=
  (segmentPosition (intervalLengths start extra)).trans (finCongr (intervalRefinement_length B h))

private theorem intervalRefinementLabel_val
    (i : Fin (B.length - extra)) (j : Fin (intervalLengths start extra i + 1)) :
    (intervalRefinementLabel B h ⟨i, j⟩).val =
      i.val + j.val + (if start < i.val then extra else 0) :=
  intervalPosition_val start extra i j

/-- The shape obtained by grouping the contiguous interval into one block. -/
def intervalCoarseShape : BlockShape N where
  length := B.length - extra
  size i := ∑ j : Fin (intervalLengths start extra i + 1), B.size (intervalRefinementLabel B h ⟨i, j⟩)
  positive i := Finset.sum_pos (fun j _ => B.positive (intervalRefinementLabel B h ⟨i, j⟩))
    ⟨0, Finset.mem_univ _⟩
  sum_eq := by
    rw [← Fintype.sum_sigma']
    exact (Fintype.sum_equiv (intervalRefinementLabel B h) _ _ fun _ => rfl).trans B.sum_eq

/-- The original fine blocks as a refinement of the grouped shape. -/
def intervalRefinement : BlockRefinement (intervalCoarseShape B h) := fun i =>
  ⟨intervalLengths start extra i + 1, fun j => B.size (intervalRefinementLabel B h ⟨i, j⟩),
    fun j => B.positive (intervalRefinementLabel B h ⟨i, j⟩), rfl⟩

theorem intervalRefinement_flatten : (intervalCoarseShape B h).flatten (intervalRefinement B h) = B := by
  let C := intervalCoarseShape B h
  let R := intervalRefinement B h
  refine BlockShape.ext_of_size (intervalRefinement_length B h) fun j => ?_
  obtain ⟨q, rfl⟩ := (C.flattenBlockEquiv R).surjective j
  rw [C.flatten_size_flattenBlockEquiv]
  rfl

variable {F : Type} [RCLike F]

/-- The inner block data of a fine induction in the interval refinement. -/
abbrev intervalInnerBlocks (π : Blocks F B) (i : Fin (intervalCoarseShape B h).length) :
    Blocks F ((intervalRefinement B h) i) :=
  fun j => π (intervalRefinementLabel B h ⟨i, j⟩)

/-- Subtract the coarse parameter to recover the inner exponents of the refinement. -/
abbrev intervalInnerParameter (t : Fin B.length → ℂ) (s : Fin (intervalCoarseShape B h).length → ℂ)
    (i : Fin (intervalCoarseShape B h).length) (j : Fin ((intervalRefinement B h) i).length) : ℂ :=
  t (intervalRefinementLabel B h ⟨i, j⟩) - s i

/-- The flattened block data and exponents recover the original fine induction. -/
theorem intervalRefinement_inducingData (π : Blocks F B) (t : Fin B.length → ℂ)
    (s : Fin (intervalCoarseShape B h).length → ℂ) :
    HEq (flattenedBlocks (intervalInnerBlocks B h π)) π ∧
      HEq (complexRefinedParameter (intervalCoarseShape B h) (intervalRefinement B h)
        (intervalInnerParameter B h t s) s) t := by
  let C := intervalCoarseShape B h
  let R := intervalRefinement B h
  let e := C.flattenBlockEquiv R
  let e' := intervalRefinementLabel B h
  have hdata := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (intervalInnerBlocks B h π)) (π' := π)
    (s := complexRefinedParameter C R (intervalInnerParameter B h t s) s) (s' := t)
    e e' (fun _ => rfl) (C.flatten_size_flattenBlockEquiv R) ?_ ?_
  · exact hdata.2.2
  · intro q
    change HEq (intervalInnerBlocks B h π (e.symm (e q)).1 (e.symm (e q)).2) (π (e' q))
    rw [Equiv.symm_apply_apply]
    rfl
  · intro q
    change s (e.symm (e q)).1 + intervalInnerParameter B h t s (e.symm (e q)).1
      (e.symm (e q)).2 = t (e' q)
    rw [Equiv.symm_apply_apply]
    change s q.1 + (t (e' q) - s q.1) = t (e' q)
    abel

private theorem intervalRefinementLabel_mem_iff
    (q : Σ i : Fin (B.length - extra), Fin (intervalLengths start extra i + 1)) :
    start ≤ (intervalRefinementLabel B h q).val ∧
      (intervalRefinementLabel B h q).val < start + (extra + 1) ↔ q.1.val = start := by
  obtain ⟨i, j⟩ := q
  rw [intervalRefinementLabel_val]
  change start ≤ i.val + j.val + (if start < i.val then extra else 0) ∧
    i.val + j.val + (if start < i.val then extra else 0) < start + (extra + 1) ↔ i.val = start
  have hj : j.val < (if i.val = start then extra else 0) + 1 := j.isLt
  by_cases hi : i.val = start
  · have hn : ¬ start < i.val := by omega
    rw [ite_eq_left hi] at hj
    simp only [ite_eq_right hn, add_zero]
    omega
  · rw [ite_eq_right hi, zero_add] at hj
    split_ifs <;> omega

private noncomputable def intervalRefinementFiber (i : Fin (B.length - extra)) :
    Fin (intervalLengths start extra i + 1) ≃ {j : Fin B.length // ((intervalRefinementLabel B h).symm j).1 = i} :=
  Equiv.ofBijective
    (fun j => ⟨intervalRefinementLabel B h ⟨i, j⟩, by rw [Equiv.symm_apply_apply]⟩) (by
    constructor
    · intro j j' he
      have he' := (intervalRefinementLabel B h).injective (congrArg Subtype.val he)
      exact Fin.ext (congrArg (fun q => q.2.val) he')
    · rintro ⟨j, hj⟩
      obtain ⟨⟨i', p⟩, rfl⟩ := (intervalRefinementLabel B h).surjective j
      rw [Equiv.symm_apply_apply] at hj
      change i' = i at hj
      subst i'
      exact ⟨p, rfl⟩)

variable (w : Equiv.Perm (Fin B.length))
  (hw : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → w j = j)

include hw in
private theorem intervalRefinementLabel_outer (j : Fin B.length) :
    ((intervalRefinementLabel B h).symm (w j)).1 = ((intervalRefinementLabel B h).symm j).1 := by
  by_cases hj : start ≤ j.val ∧ j.val < start + (extra + 1)
  · have hwj : start ≤ (w j).val ∧ (w j).val < start + (extra + 1) := by
      by_contra hn
      have he : w j = j := w.injective (hw (w j) hn)
      exact hn (he.symm ▸ hj)
    apply Fin.ext
    have h₁ := (intervalRefinementLabel_mem_iff B h ((intervalRefinementLabel B h).symm j)).mp
      (by simpa only [Equiv.apply_symm_apply] using hj)
    have h₂ := (intervalRefinementLabel_mem_iff B h ((intervalRefinementLabel B h).symm (w j))).mp
      (by simpa only [Equiv.apply_symm_apply] using hwj)
    exact h₂.trans h₁.symm
  · rw [hw j hj]

/-- Restrict a permutation supported in the grouped interval to the inner blocks. -/
noncomputable def intervalInnerPermutation (i : Fin (intervalCoarseShape B h).length) :
    Equiv.Perm (Fin ((intervalRefinement B h) i).length) :=
  (intervalRefinementFiber B h i).symm.permCongr
    (w.subtypePerm fun j => by rw [intervalRefinementLabel_outer B h w hw j])

theorem intervalInnerPermutation_label (i : Fin (intervalCoarseShape B h).length)
    (j : Fin ((intervalRefinement B h) i).length) :
    intervalRefinementLabel B h ⟨i, intervalInnerPermutation B h w hw i j⟩ =
      w (intervalRefinementLabel B h ⟨i, j⟩) := by
  let e := intervalRefinementFiber B h i
  change (e (intervalInnerPermutation B h w hw i j)).val = w (e j).val
  unfold intervalInnerPermutation
  change (e (e.symm.permCongr _ j)).val = w (e j).val
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-- Restrictions outside the grouped interval are identity permutations. -/
theorem intervalInnerPermutation_one (i : Fin (intervalCoarseShape B h).length)
    (hi : i.val ≠ start) : intervalInnerPermutation B h w hw i = 1 := by
  ext j
  have he := (intervalRefinementLabel B h).injective
    ((intervalInnerPermutation_label B h w hw i j).trans
      (hw _ (mt (intervalRefinementLabel_mem_iff B h ⟨i, j⟩).mp hi)))
  exact congrArg (fun q => q.2.val) he

/-- Flattening the restrictions recovers the original permutation. -/
theorem intervalInternalPermutation_heq :
    HEq (internalRefinementPermutation (intervalCoarseShape B h) (intervalRefinement B h)
      (intervalInnerPermutation B h w hw)) w :=
  finPermutation_heq_of_val (intervalRefinement_length B h) fun j => by
    let C := intervalCoarseShape B h
    let R := intervalRefinement B h
    change (internalRefinementPermutation C R _ j).val =
      (w (Fin.cast (intervalRefinement_length B h) j)).val
    obtain ⟨⟨i, p⟩, rfl⟩ := (C.flattenBlockEquiv R).surjective j
    rw [internalRefinementPermutation_apply]
    exact congrArg Fin.val (intervalInnerPermutation_label B h w hw i p)

/-- Regrouping an interval preserves the fine shape, and a permutation
supported on it acts internally in the refinement. -/
def DiscreteSeriesPointIntervalRefinementStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (start extra : ℕ) (h : start + (extra + 1) ≤ B.length)
    (w : Equiv.Perm (Fin B.length))
    (hw : ∀ j, ¬ (start ≤ j.val ∧ j.val < start + (extra + 1)) → w j = j),
    (intervalCoarseShape B h).flatten (intervalRefinement B h) = B ∧
    HEq (internalRefinementPermutation (intervalCoarseShape B h) (intervalRefinement B h)
      (intervalInnerPermutation B h w hw)) w

theorem discreteSeriesPointIntervalRefinement : DiscreteSeriesPointIntervalRefinementStatement :=
  fun _ B _ _ h w hw => ⟨intervalRefinement_flatten B h, intervalInternalPermutation_heq B h w hw⟩

end Langlands.NormalizedIntertwining.Archimedean
