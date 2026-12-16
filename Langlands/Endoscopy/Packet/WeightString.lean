import Langlands.Endoscopy.Packet.OverlapParity

/-! # Infinitesimal weight strings and the distinguished component element -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical
open Parameter.DualPairs
variable {α : Type*} {D : α → α} {d : ℕ}

/-- A string of classes on which duality acts by reversal. -/
structure WeightString (D : α → α) (d : ℕ) where
  entry : Fin d → α
  reverse : ∀ j, D (entry j) = entry j.rev

namespace WeightString
variable (S : WeightString D d)

/-- The multiset of all weights, retaining repetitions. -/
def classes : Multiset α := ∑ j, {S.entry j}

/-- One member of every pair of positions exchanged by reversal. -/
def lower : Multiset α := ∑ j : Fin d, if j < j.rev then {S.entry j} else 0

/-- The unpaired middle position, when it exists. -/
def middle : Multiset α := if h : Even d then 0 else {S.entry ⟨d / 2, by
  rw [Nat.even_iff] at h; omega⟩}

theorem classes_stable : S.classes.map D = S.classes := by
  change Multiset.mapAddMonoidHom D (∑ j, {S.entry j}) = _
  rw [map_sum]
  simpa only [Multiset.mapAddMonoidHom_apply, Multiset.map_singleton, S.reverse,
    classes, Fin.revPerm_apply] using Equiv.sum_comp (Fin.revPerm (n := d))
      (fun i => ({S.entry i} : Multiset α))

theorem middle_eq : S.middle = ∑ j : Fin d, if j.rev = j then {S.entry j} else 0 := by
  unfold middle
  split_ifs with h
  · symm
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    rw [Nat.even_iff] at h
    simp only [← Fin.val_inj, Fin.val_rev]
    omega
  · rw [Nat.even_iff] at h
    let i : Fin d := ⟨d / 2, by omega⟩
    have he (j : Fin d) : j.rev = j ↔ j = i := by
      simp only [← Fin.val_inj, Fin.val_rev, i]
      omega
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

theorem classes_eq : S.classes = S.lower + S.lower.map D + S.middle := by
  have hm : S.lower.map D = ∑ j : Fin d, if j.rev < j then {S.entry j} else 0 := by
    change Multiset.mapAddMonoidHom D (∑ j : Fin d, if j < j.rev then {S.entry j} else 0) = _
    rw [map_sum, ← Equiv.sum_comp (Fin.revPerm (n := d)) (fun j =>
      if j.rev < j then ({S.entry j} : Multiset α) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i < i.rev <;> simp [h, S.reverse]
  rw [hm, middle_eq, lower, classes, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i i.rev with h | h | h
  · simp [h,h.not_gt,h.ne']
  · simp [h.symm]
  · simp [h,h.not_gt,h.ne]

theorem overlapWeight_classes (T : Multiset α) (hD : Function.Involutive D) :
    overlapWeight D T S.classes = overlapWeight D T S.middle := by
  have he : overlapWeight D T (S.lower.map D) = overlapWeight D T S.lower := by
    apply Finset.sum_congr rfl
    intro a ha
    have h := (Finset.mem_filter.mp ha).2.1
    exact congrArg Nat.cast (by simpa only [h] using
      Multiset.count_map_eq_count' D S.lower hD.injective a)
  rw [classes_eq, map_add, map_add, he, CharTwo.add_self_eq_zero, zero_add]

theorem overlapWeight_even (T : Multiset α) (hD : Function.Involutive D) (hd : Even d) :
    overlapWeight D T S.classes = 0 := by
  rw [S.overlapWeight_classes T hD, middle, dite_eq_left hd, map_zero]

end WeightString

variable {ι : Type*} [Fintype ι] {a : ι → ℕ} (S : ∀ i, WeightString D (a i))

theorem overlapParity_arthurElement (hD : Function.Involutive D) :
    overlapParity D (fun i => (S i).classes) (arthurElement a) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : Even (a i)
  · rw [(S i).overlapWeight_even _ hD hi, mul_zero]
  · simp [arthurElement, hi]

end Langlands.Endoscopy.Packet
