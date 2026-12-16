import Langlands.Global.GeneralLinearResidualDatumSegmentAlignment
import Langlands.Global.GeneralLinearResidualIntervalContourSum

/-! # The ordered tail list on a labelled interval chart -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {α : Type*}

private theorem list_set_marked (p : List (LabelledInterval α)) (k : ℕ) (hk : k < p.length)
    (a : LabelledInterval α) : p.set k a = p.take k ++ a :: p.drop (k + 1) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp [ih k hk]

theorem markInterval_lengthen_intervals (p : List (LabelledInterval α)) (k : Fin p.length) :
    (markInterval p k).lengthen.intervals = p.set k.val ((p.get k).1 + 1, (p.get k).2) := by
  rw [list_set_marked p k.val k.isLt]
  rfl

namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b) (L : Fin D.k → α)

/-- Drop the first `t` intervals and keep the order and the label at each
remaining position. The first component stores the length minus one. -/
def tailIntervals (t : ℕ) : List (LabelledInterval α) :=
  List.ofFn fun i : Fin (D.k - t) =>
    let h : Fin D.k := ⟨t + i.val, by omega⟩
    (D.m h - 1, L h)

@[simp] theorem length_tailIntervals (t : ℕ) :
    (D.tailIntervals L t).length = D.k - t := List.length_ofFn

/-- The chart index of a position in the tail. -/
def tailSlot (t : ℕ) (k : Fin (D.tailIntervals L t).length) : Fin D.k :=
  ⟨t + k.val, by have := D.length_tailIntervals L t; omega⟩

theorem get_tailIntervals (t : ℕ) (k : Fin (D.tailIntervals L t).length) :
    (D.tailIntervals L t).get k = (D.m (D.tailSlot L t k) - 1, L (D.tailSlot L t k)) := by
  obtain ⟨k, hk⟩ := k
  rw [List.get_eq_getElem]
  simp only [tailIntervals, List.getElem_ofFn, tailSlot]

theorem getElem_tailIntervals (t k : ℕ) (hk : k < (D.tailIntervals L t).length) :
    (D.tailIntervals L t)[k] = (D.m (D.tailSlot L t ⟨k, hk⟩) - 1, L (D.tailSlot L t ⟨k, hk⟩)) := by
  exact D.get_tailIntervals L t ⟨k, hk⟩

theorem tailIntervals_cons (j : Fin D.k) :
    D.tailIntervals L j.val = (D.m j - 1, L j) :: D.tailIntervals L (j.val + 1) := by
  apply List.ext_getElem
  · rw [List.length_cons, length_tailIntervals, length_tailIntervals]
    omega
  intro k hk hk'
  cases k with
  | zero =>
    rw [List.getElem_cons_zero, getElem_tailIntervals]
    rw [show D.tailSlot L j.val ⟨0, hk⟩ = j by apply Fin.ext; simp [tailSlot]]
  | succ k =>
    rw [List.getElem_cons_succ, getElem_tailIntervals, getElem_tailIntervals]
    have hslot : D.tailSlot L j.val ⟨k + 1, hk⟩ = D.tailSlot L (j.val + 1) ⟨k, by simpa using hk'⟩ := by
      apply Fin.ext
      simp only [tailSlot]
      omega
    rw [hslot]

/-- Match the later targets to the occurrences of the moving label, including
all repeated occurrences. -/
def joinTargetsEquiv (j : Fin D.k) :
    ↥(D.joinTargets L j) ≃ ↥(intervalPositions (L j) (D.tailIntervals L (j.val + 1))) where
  toFun h := by
    obtain ⟨hgt, heq⟩ := mem_joinTargets.mp h.property
    let k : Fin (D.tailIntervals L (j.val + 1)).length := ⟨h.val.val - (j.val + 1), by
      rw [length_tailIntervals]; omega⟩
    refine ⟨k, mem_intervalPositions.mpr ?_⟩
    rw [get_tailIntervals]
    have hv : D.tailSlot L (j.val + 1) k = h.val := by
      apply Fin.ext
      simp only [tailSlot, k]
      omega
    rw [hv]
    exact heq.symm
  invFun k := by
    refine ⟨D.tailSlot L (j.val + 1) k.val, mem_joinTargets.mpr ⟨?_, ?_⟩⟩
    · change j.val < j.val + 1 + k.val.val
      omega
    · have heq := mem_intervalPositions.mp k.property
      rw [get_tailIntervals] at heq
      exact heq.symm
  left_inv h := by
    have := (mem_joinTargets.mp h.property).1
    apply Subtype.ext
    apply Fin.ext
    change j.val + 1 + (h.val.val - (j.val + 1)) = h.val.val
    omega
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    change j.val + 1 + k.val.val - (j.val + 1) = k.val.val
    omega

@[simp] theorem joinTargetsEquiv_val (j : Fin D.k) (h : ↥(D.joinTargets L j)) :
    (D.joinTargetsEquiv L j h).val.val = h.val.val - (j.val + 1) := rfl

@[simp] theorem tailSlot_joinTargetsEquiv (j : Fin D.k) (h : ↥(D.joinTargets L j)) :
    D.tailSlot L (j.val + 1) (D.joinTargetsEquiv L j h).val = h.val := by
  exact congrArg Subtype.val ((D.joinTargetsEquiv L j).left_inv h)

variable {D L} {B : HeightIntervalChart b} {x : D.Centre} {y : B.Centre} {j : Fin D.k}
    {i : Fin B.k} {σ : Fin B.k → Fin D.k}

theorem IsJoinBase.marked_index {h : ↥(D.joinTargets L j)}
    (H : D.IsJoinBase x j h.val B y i σ) :
    i.val = j.val + (D.joinTargetsEquiv L j h).val.val := by
  have hjh := (mem_joinTargets.mp h.property).1
  have hi := H.2.1 i
  rw [H.2.2.1, ite_eq_right (not_lt.mpr (H.tail hjh))] at hi
  rw [joinTargetsEquiv_val]
  omega

/-- Lengthening the marked occurrence gives the exact new ordered list,
including when several lengths and labels coincide. -/
theorem IsJoinBase.tailIntervals_eq {h : ↥(D.joinTargets L j)}
    (H : D.IsJoinBase x j h.val B y i σ) (hk : B.k + 1 = D.k) :
    B.tailIntervals (L ∘ σ) j.val =
      (markInterval (D.tailIntervals L (j.val + 1)) (D.joinTargetsEquiv L j h).val).lengthen.intervals := by
  rw [markInterval_lengthen_intervals]
  apply List.ext_getElem
  · rw [List.length_set, length_tailIntervals, length_tailIntervals]
    omega
  intro k hleft hright
  rw [List.length_set] at hright
  let v := B.tailSlot (L ∘ σ) j.val ⟨k, hleft⟩
  let w := D.tailSlot L (j.val + 1) ⟨k, hright⟩
  have hσ : σ v = w := by
    apply Fin.ext
    rw [H.2.1]
    simp only [v, w, tailSlot]
    split <;> omega
  have hvi : v = i ↔ k = (D.joinTargetsEquiv L j h).val.val := by
    rw [← Fin.val_inj, H.marked_index]
    simp [v, tailSlot]
  rw [List.getElem_set, getElem_tailIntervals, getElem_tailIntervals]
  change (B.m v - 1, L (σ v)) = _
  rw [H.2.2.2.1 v, hσ]
  by_cases he : k = (D.joinTargetsEquiv L j h).val.val
  · have heq : (⟨k, hright⟩ : Fin (D.tailIntervals L (j.val + 1)).length) =
        (D.joinTargetsEquiv L j h).val := Fin.ext he
    have hw : w = h.val := by unfold w; rw [heq, tailSlot_joinTargetsEquiv]
    rw [ite_eq_left (hvi.mpr he), hw, ite_eq_left he.symm, get_tailIntervals, tailSlot_joinTargetsEquiv]
    simp only [Prod.mk.injEq, and_true]
    have := D.hm h.val
    omega
  · rw [ite_eq_right (mt hvi.mp he)]
    simp only [zero_add, Ne.symm he, ite_false, w]

/-- Mark an interval of the tail using its chart index. -/
def markTail (D : HeightIntervalChart b) (L : Fin D.k → α) (t : ℕ) (i : Fin D.k) (hi : t ≤ i.val) :
    MarkedIntervalList α :=
  markInterval (D.tailIntervals L t) ⟨i.val - t, by rw [length_tailIntervals]; omega⟩

theorem markTail_interval (t : ℕ) (hi : t ≤ j.val) :
    (D.markTail L t j hi).interval = (D.m j - 1, L j) := by
  unfold markTail markInterval
  dsimp only
  rw [get_tailIntervals]
  have he : D.tailSlot L t ⟨j.val - t, by rw [length_tailIntervals]; omega⟩ = j := by
    apply Fin.ext
    exact Nat.add_sub_of_le hi
  rw [he]

private theorem markInterval_eq_of_intervals (p : List (LabelledInterval α)) (k : Fin p.length)
    (m : MarkedIntervalList α) (he : p = m.intervals) (hk : k.val = m.before.length) :
    markInterval p k = m := by
  subst p
  obtain ⟨b, a, d⟩ := m
  have h : k = ⟨b.length, by simp [MarkedIntervalList.intervals]⟩ := Fin.ext hk
  subst k
  simp [markInterval, MarkedIntervalList.intervals]

theorem IsJoinBase.markTail_eq {h : ↥(D.joinTargets L j)}
    (H : D.IsJoinBase x j h.val B y i σ) (hk : B.k + 1 = D.k) :
    B.markTail (L ∘ σ) j.val i (H.tail (mem_joinTargets.mp h.property).1) =
      (markInterval (D.tailIntervals L (j.val + 1)) (D.joinTargetsEquiv L j h).val).lengthen := by
  apply markInterval_eq_of_intervals _ _ _ (H.tailIntervals_eq hk)
  let k := (D.joinTargetsEquiv L j h).val
  change i.val - j.val = ((D.tailIntervals L (j.val + 1)).take k.val).length
  rw [List.length_take, min_eq_left k.isLt.le, H.marked_index, Nat.add_sub_cancel_left]

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
