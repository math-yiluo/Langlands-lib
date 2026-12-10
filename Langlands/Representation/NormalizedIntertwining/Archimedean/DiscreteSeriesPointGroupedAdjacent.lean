import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedReindexing

/-! # Adjacent transpositions within an interval group -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private intervalLengths from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
open private intervalRefinementLabel_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalRefinement

set_option autoImplicit false

variable {m start : ℕ} (h : start + (1 + 1) ≤ m)

/-- The order map exchanging the segments in positions `start` and `start + 1`. -/
def adjacentSegmentTransposition : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨start, by omega⟩ ⟨start + 1, by omega⟩

variable (n k : Fin m → ℕ)

private theorem adjacentSegmentTransposition_supported (j : Fin m)
    (hj : ¬ (start ≤ j.val ∧ j.val < start + (1 + 1))) :
    adjacentSegmentTransposition h j = j := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    have hv : j.val = start := congrArg Fin.val he
    exact hj (by omega)
  · intro he
    have hv : j.val = start + 1 := congrArg Fin.val he
    exact hj (by omega)

/-- Restrict the adjacent transposition to each group of the interval refinement. -/
noncomputable def groupedAdjacentSegmentOrder (i : Fin (groupedSegmentShape n k h).length) :
    Equiv.Perm (Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) :=
  intervalInnerPermutation (segmentBlockShape n k) h (adjacentSegmentTransposition h)
    (adjacentSegmentTransposition_supported h) i

theorem groupedAdjacentSegmentOrder_one (i : Fin (groupedSegmentShape n k h).length)
    (hi : i.val ≠ start) : groupedAdjacentSegmentOrder h n k i = 1 :=
  intervalInnerPermutation_one (segmentBlockShape n k) h (adjacentSegmentTransposition h)
    (adjacentSegmentTransposition_supported h) i hi

theorem groupedAdjacentSegment_reindex_one (i : Fin (groupedSegmentShape n k h).length)
    (hi : i.val ≠ start) :
    segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (groupedAdjacentSegmentOrder h n k i) = 1 := by
  rw [groupedAdjacentSegmentOrder_one h n k i hi]
  apply Equiv.ext
  intro j
  let k' := k ∘ groupedSegmentIndex n k h i
  obtain ⟨⟨p, q⟩, rfl⟩ := (segmentPosition k').surjective j
  exact segmentReindexPermutation_position k' 1 p q

theorem groupedAdjacentSegment_length (i : Fin (groupedSegmentShape n k h).length)
    (hi : i.val = start) : ((intervalRefinement (segmentBlockShape n k) h) i).length = 2 := by
  change intervalLengths start 1 i + 1 = 2
  simp [intervalLengths, hi]

theorem groupedAdjacentSegment_index_val (i : Fin (groupedSegmentShape n k h).length)
    (hi : i.val = start) (j : Fin ((intervalRefinement (segmentBlockShape n k) h) i).length) :
    (groupedSegmentIndex n k h i j).val = start + j.val := by
  simpa only [hi, lt_irrefl, ite_false, add_zero] using
    intervalRefinementLabel_val (segmentBlockShape n k) h i j

private theorem groupedAdjacentSegmentOrder_eq :
    groupedSegmentOrder n k h (groupedAdjacentSegmentOrder h n k) = adjacentSegmentTransposition h := by
  apply Equiv.ext
  intro j
  obtain ⟨⟨i, p⟩, rfl⟩ := (intervalRefinementLabel (segmentBlockShape n k) h).surjective j
  exact (groupedSegmentOrder_apply n k h (groupedAdjacentSegmentOrder h n k) i p).trans
    (intervalInnerPermutation_label (segmentBlockShape n k) h (adjacentSegmentTransposition h)
      (adjacentSegmentTransposition_supported h) i p)

/-- The adjacent transposition of whole segments induces the internal fine reindexing. -/
def DiscreteSeriesGroupedAdjacentStatement : Prop :=
  ∀ (m start : ℕ) (h : start + (1 + 1) ≤ m) (n k : Fin m → ℕ),
    HEq (internalRefinementPermutation (groupedSegmentShape n k h) (groupedSegmentRefinement n k h)
      (fun i => segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (groupedAdjacentSegmentOrder h n k i)))
      (segmentReindexPermutation k (adjacentSegmentTransposition h))

theorem discreteSeriesGroupedAdjacent : DiscreteSeriesGroupedAdjacentStatement := by
  intro m start h n k
  rw [← groupedAdjacentSegmentOrder_eq h n k]
  exact groupedSegmentReindexing n k h (groupedAdjacentSegmentOrder h n k)

end Langlands.NormalizedIntertwining.Archimedean
