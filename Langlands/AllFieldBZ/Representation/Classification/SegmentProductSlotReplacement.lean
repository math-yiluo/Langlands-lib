import Langlands.AllFieldBZ.Representation.Classification.AdjacentSegmentSwapLifting
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductConcatenation
import Langlands.Representation.Classification.SegmentProductSlotReplacement

/-! Replacing the actual blocks in one merged slot of an ordered product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.AdjacentSegmentSwapLifting

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}
  {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (j : ℕ) (h : j + 1 < d.length)

variable (a : SegmentProductDatum.{uV,uF} T
  ((d.shape.adjacentMerge j h).size (d.shape.adjacentMergeIndex j h)))

/-- Use the supplied datum at the merged slot, preserving each other fiber. -/
def replacementFiber (k : Fin (d.shape.adjacentMerge j h).length) :
    SegmentProductDatum.{uV,uF} T ((d.shape.adjacentMerge j h).size k) :=
  Function.update (directFiber d j h) (d.shape.adjacentMergeIndex j h) a k

@[simp]
theorem replacementFiber_at_slot :
    replacementFiber d j h a (d.shape.adjacentMergeIndex j h) = a :=
  Function.update_self _ _ _

theorem replacementFiber_of_ne (k : Fin (d.shape.adjacentMerge j h).length)
    (hk : k ≠ d.shape.adjacentMergeIndex j h) :
    replacementFiber d j h a k = directFiber d j h k :=
  Function.update_of_ne hk _ _

/-- All untouched actual blocks, and all supplied ones in the merged slot,
retain the segment socle property. -/
theorem replacementFiber_socles (hd : d.HasSegmentSocles) (ha : a.HasSegmentSocles)
    (k : Fin (d.shape.adjacentMerge j h).length) : (replacementFiber d j h a k).HasSegmentSocles := by
  by_cases hk : k = d.shape.adjacentMergeIndex j h
  · subst k
    rw [replacementFiber_at_slot]
    exact ha
  · rw [replacementFiber_of_ne d j h a k hk]
    exact directFiber_socles d j h hd k

private theorem replacementFiber_segments_of_ne (k : Fin (d.shape.adjacentMerge j h).length)
    (hk : k.val ≠ j) :
    List.ofFn (replacementFiber d j h a k).segments =
      [d.segments ⟨k.val + (if j < k.val then 1 else 0), by
        have hk' : k.val < d.length - 1 := k.isLt
        split <;> omega⟩] := by
  rw [replacementFiber_of_ne d j h a k (fun hEq => hk (congrArg Fin.val hEq))]
  have hlen : (directFiber d j h k).length = 1 := d.shape.adjacentRefinement_length_of_ne j h k hk
  rw [List.ofFn_congr hlen]
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  change d.segments (d.shape.adjacentBlockEquiv j h ⟨k, Fin.cast hlen.symm 0⟩) = _
  apply congrArg d.segments
  apply Fin.ext
  rw [d.shape.adjacentBlockEquiv_val j h]
  rfl

/-- The concatenated datum has the prescribed replacement list, with the
original prefix and suffix in their original order. -/
theorem concatenate_replacementFiber_segments :
    List.ofFn (SegmentProductDatum.concatenate (d.shape.adjacentMerge j h)
      (replacementFiber d j h a)).segments =
      (List.ofFn d.segments).take j ++ List.ofFn a.segments ++
        (List.ofFn d.segments).drop (j + 2) := by
  rw [SegmentProductDatum.concatenate_segments]
  let g : Fin (d.length - 1) → List (Segment.{uV,uF} T) :=
    fun k => List.ofFn (replacementFiber d j h a k).segments
  change (List.ofFn g).flatten = _
  have hl (k : Fin (d.length - 1)) (hk : k.val < j) :
      g k = [d.segments ⟨k.val, by omega⟩] := by
    simpa only [g, ite_eq_right (by omega : ¬ j < k.val), Nat.add_zero] using
      replacementFiber_segments_of_ne d j h a k (by omega)
  have hr (k : Fin (d.length - 1)) (hk : j < k.val) :
      g k = [d.segments ⟨k.val + 1, by have := k.isLt; omega⟩] := by
    simpa only [g, ite_eq_left hk] using replacementFiber_segments_of_ne d j h a k (by omega)
  refine (FiniteConcatenation.flatten_ofFn_adjacent j h d.segments g hl hr).trans ?_
  change (List.ofFn d.segments).take j ++
    List.ofFn (replacementFiber d j h a (d.shape.adjacentMergeIndex j h)).segments ++
    (List.ofFn d.segments).drop (j + 2) = _
  rw [replacementFiber_at_slot]

end Langlands.AllFieldBZ.Classification.AdjacentSegmentSwapLifting
