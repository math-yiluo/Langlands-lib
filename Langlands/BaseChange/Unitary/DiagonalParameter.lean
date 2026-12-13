import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Group.Prod

/-! # Independent coordinates in a reversed diagonal similitude equation -/

set_option autoImplicit false
noncomputable section

namespace Langlands.BaseChange.Unitary.DiagonalParameter

universe u v

/-- One index per reversal orbit, including the middle index if present. -/
abbrev First (n : ℕ) := {i : Fin n // i ≤ i.rev}

/-- One free multiplier coordinate exactly when there is no middle index. -/
abbrev Extra (n : ℕ) := {_j : Unit // ∀ i : Fin n, i ≠ i.rev}

variable {G : Type u} {H : Type v} [CommGroup G] [CommGroup H]
  (c : G →* G) (s : H →* G) {n : ℕ}

/-- Keep the first coordinate in each orbit and the free multiplier, if present. -/
def project : ((Fin n → G) × H) →* ((First n → G) × (Extra n → H)) where
  toFun x := (fun i => x.1 i.val, fun _ => x.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal similitude equation with reversal. -/
def Relation (x : (Fin n → G) × H) : Prop := ∀ i, x.1 i * c (x.1 i.rev) = s x.2

variable (hc : Function.Involutive c) (hs : Function.Injective s)
  (hsc : ∀ a, c (s a) = s a) (hn : ∀ x, ∃ a, x * c x = s a)

include hs in
theorem injective {x y : (Fin n → G) × H} (hx : Relation c s x) (hy : Relation c s y)
    (h : project x = project y) : x = y := by
  have h₀ (i : Fin n) (hi : i ≤ i.rev) : x.1 i = y.1 i := congrFun (congrArg Prod.fst h) ⟨i,hi⟩
  have he : x.2 = y.2 := by
    by_cases hmid : ∃ i : Fin n, i = i.rev
    · obtain ⟨i,hi⟩ := hmid
      apply hs
      rw [← hx i, ← hy i, ← hi, h₀ i hi.le]
    · exact congrFun (congrArg Prod.snd h) ⟨(), fun i h => hmid ⟨i,h⟩⟩
  refine Prod.ext (funext fun i => ?_) he
  by_cases hi : i ≤ i.rev
  · exact h₀ i hi
  · have e := h₀ i.rev (by rw [Fin.rev_rev]; exact le_of_not_ge hi)
    apply mul_right_cancel (b := c (x.1 i.rev))
    rw [hx, e, hy, he]

private theorem unique_middle {i j : Fin n} (hi : i = i.rev) (hj : j = j.rev) : i = j := by
  have h := congrArg Fin.val hi
  have h' := congrArg Fin.val hj
  rw [Fin.val_rev] at h h'
  omega

include hn in
private theorem multiplier (x : First n → G) (y : Extra n → H) :
    ∃ a : H, (∀ j, a = y j) ∧ ∀ (i : Fin n) (h : i = i.rev),
      x ⟨i,h.le⟩ * c (x ⟨i,h.le⟩) = s a := by
  by_cases hmid : ∃ i : Fin n, i = i.rev
  · obtain ⟨i,hi⟩ := hmid
    obtain ⟨a,ha⟩ := hn (x ⟨i,hi.le⟩)
    refine ⟨a, fun j => (j.property i hi).elim, ?_⟩
    intro j hj
    obtain rfl := unique_middle hi hj
    exact ha
  · let j : Extra n := ⟨(), fun i h => hmid ⟨i,h⟩⟩
    exact ⟨y j, fun k => congrArg y (Subsingleton.elim _ _), fun i h => (hmid ⟨i,h⟩).elim⟩

include hn hc hsc in
theorem lift (p : (First n → G) × (Extra n → H)) :
    ∃ x : (Fin n → G) × H, Relation c s x ∧ project x = p := by
  obtain ⟨a,ha,hm⟩ := multiplier c s hn p.1 p.2
  let x : Fin n → G := fun i => if h : i ≤ i.rev then p.1 ⟨i,h⟩
    else s a / c (p.1 ⟨i.rev, by rw [Fin.rev_rev]; exact le_of_not_ge h⟩)
  have left (i : Fin n) (h : i ≤ i.rev) : x i = p.1 ⟨i,h⟩ := dite_eq_left h
  have right (i : Fin n) (h : i.rev < i) : x i * c (x i.rev) = s a := by
    rw [left i.rev (by rw [Fin.rev_rev]; exact h.le)]
    unfold x
    rw [dite_eq_right h.not_ge, div_mul_cancel]
  refine ⟨(x,a), ?_, Prod.ext (funext fun i => left i i.property) (funext ha)⟩
  intro i
  change x i * c (x i.rev) = s a
  rcases lt_trichotomy i i.rev with h|h|h
  · have he := right i.rev (by rw [Fin.rev_rev]; exact h)
    rw [Fin.rev_rev] at he
    have he' := congrArg c he
    rw [map_mul, hc, hsc, mul_comm] at he'
    exact he'
  · rw [← h, left i h.le]
    exact hm i h
  · exact right i h

end Langlands.BaseChange.Unitary.DiagonalParameter
