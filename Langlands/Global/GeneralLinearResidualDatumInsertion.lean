import Langlands.Global.GeneralLinearResidualDatumTailIntervals

/-! # Inserting a stationary singleton into a labelled interval chart -/
noncomputable section
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation NumberField
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b n : ℕ} {α : Type*} (D : HeightIntervalChart b)

/-- A change of order of the intervals. `e` sends new indices to old ones, and
all slots of an interval retain their internal order. -/
def reindex (e : Equiv.Perm (Fin D.k)) : HeightIntervalChart b where
  k := D.k
  hk := D.hk
  m := D.m ∘ e
  d := D.d ∘ e
  hm := fun i => D.hm (e i)
  hd := fun i => D.hd (e i)
  slots := D.slots.trans (Equiv.sigmaCongrLeft (β := fun i => Fin (D.m i)) e).symm

theorem slots_reindex (e : Equiv.Perm (Fin D.k)) (a : Fin b) :
    Equiv.sigmaCongrLeft (β := fun i => Fin (D.m i)) e ((D.reindex e).slots a) = D.slots a :=
  Equiv.apply_symm_apply _ _

theorem HasDatumLabels.reindex {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {d : Fin b → ℕ} {S : ∀ i, CuspidalOperatorRealization F (d i)} {D : HeightIntervalChart b}
    {L : Fin D.k → PositiveRankCuspidalClass F} (h : D.HasDatumLabels S L)
    (e : Equiv.Perm (Fin D.k)) : (D.reindex e).HasDatumLabels S (L ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun a => ?_⟩
  exact (congrArg (fun p => L p.1) (D.slots_reindex e a)).trans (h.2 a)

/-- Move the interval `j` to position `l`, listing the old index at each new
position. The other intervals keep their relative order. -/
def insertionPerm (j l : Fin n) (hjl : j ≤ l) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i =>
    ⟨if i = l then j.val else if j ≤ i ∧ i < l then i.val + 1 else i.val, by split_ifs <;> omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i h he
    have hv := congrArg Fin.val he
    dsimp only [f] at hv
    split_ifs at hv <;> omega))

theorem insertionPerm_val (j l : Fin n) (hjl : j ≤ l) (i : Fin n) :
    (insertionPerm j l hjl i).val =
      if i = l then j.val else if j ≤ i ∧ i < l then i.val + 1 else i.val := rfl

theorem insertionPerm_last (j l : Fin n) (hjl : j ≤ l) : insertionPerm j l hjl l = j := by
  apply Fin.ext
  simp [insertionPerm_val]

theorem insertionPerm_before (j l : Fin n) (hjl : j ≤ l) {i : Fin n} (hi : i < j) :
    insertionPerm j l hjl i = i := by
  apply Fin.ext
  rw [insertionPerm_val]
  split_ifs <;> omega

variable (L : Fin D.k → α) (j : Fin D.k)

/-- The chart index selected by a gap in the list following `j`. -/
def insertionSlot (k : Fin ((D.tailIntervals L (j.val + 1)).length + 1)) : Fin D.k :=
  ⟨j.val + k.val, by have := D.length_tailIntervals L (j.val + 1); omega⟩

theorem le_insertionSlot (k : Fin ((D.tailIntervals L (j.val + 1)).length + 1)) :
    j ≤ D.insertionSlot L j k := Nat.le_add_right _ _

/-- Reordering to a gap realizes the marked insertion, including both lists
adjacent to the marked position. -/
theorem markTail_insertion (hj : D.m j = 1)
    (k : Fin ((D.tailIntervals L (j.val + 1)).length + 1)) :
    let l := D.insertionSlot L j k
    let e := insertionPerm j l (D.le_insertionSlot L j k)
    (D.reindex e).markTail (L ∘ e) j.val l (D.le_insertionSlot L j k) =
      markInsertion (L j) (D.tailIntervals L (j.val + 1)) k := by
  intro l e
  let B := D.reindex e
  let p := D.tailIntervals L (j.val + 1)
  let q := B.tailIntervals (L ∘ e) j.val
  have hl : l.val = j.val + k.val := rfl
  have hp : p.length = D.k - (j.val + 1) := D.length_tailIntervals _ _
  have hq : q.length = D.k - j.val := B.length_tailIntervals _ _
  have hget (a : ℕ) (ha : a < q.length) :
      q[a] = (D.m (e ⟨j.val + a, by omega⟩) - 1, L (e ⟨j.val + a, by omega⟩)) :=
    B.getElem_tailIntervals (L ∘ e) j.val a ha
  have hpget (a : ℕ) (ha : a < p.length) :
      p[a] = (D.m ⟨j.val + 1 + a, by omega⟩ - 1, L ⟨j.val + 1 + a, by omega⟩) :=
    D.getElem_tailIntervals L (j.val + 1) a ha
  have he (i : Fin D.k) : (e i).val =
      if i = l then j.val else if j ≤ i ∧ i < l then i.val + 1 else i.val := rfl
  have hidx : (⟨l.val - j.val, by omega⟩ : Fin q.length) = ⟨k.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  change markInterval q ⟨l.val - j.val, _⟩ = ⟨p.take k.val, (0, L j), p.drop k.val⟩
  rw [hidx]
  simp only [markInterval, MarkedIntervalList.mk.injEq, List.get_eq_getElem]
  refine ⟨List.ext_getElem (by simp only [List.length_take]; omega) ?_, ?_,
    List.ext_getElem (by simp only [List.length_drop]; omega) ?_⟩
  · intro a ha ha'
    rw [List.getElem_take, List.getElem_take, hget, hpget]
    simp only [List.length_take] at ha
    have h : e ⟨j.val + a, by omega⟩ = ⟨j.val + 1 + a, by omega⟩ := by
      apply Fin.ext
      rw [he]
      dsimp only
      simp only [Fin.ext_iff, Fin.le_iff_val_le_val, Fin.lt_def]
      split_ifs <;> omega
    rw [h]
  · rw [hget]
    have h : e ⟨j.val + k.val, by omega⟩ = j := insertionPerm_last j l _
    rw [h, hj]
  · intro a ha ha'
    rw [List.getElem_drop, List.getElem_drop, hget, hpget]
    simp only [List.length_drop] at ha
    have h : e ⟨j.val + (k.val + 1 + a), by omega⟩ = ⟨j.val + 1 + (k.val + a), by omega⟩ := by
      apply Fin.ext
      rw [he]
      dsimp only
      simp only [Fin.ext_iff, Fin.le_iff_val_le_val, Fin.lt_def]
      split_ifs <;> omega
    rw [h]

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
