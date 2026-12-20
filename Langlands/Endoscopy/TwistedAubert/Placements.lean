import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Signed placements for the fixed double cosets of a standard induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open scoped Classical
open Finset

/-- Placement of the `r` pairs of columns among `m` noncentral pairs of
rows and a central row. Every noncentral pair must be used. -/
def Placement (r m : ℕ) := {f : Fin r → Option (Fin m × Bool) //
  ∀ j, ∃ i b, f i = some (j,b)}

namespace Placement
variable {r m : ℕ}

instance : Fintype (Placement r m) := by unfold Placement; infer_instance

def count (r m : ℕ) : ℂ := Fintype.card (Placement r m)

theorem bound (x : Placement r m) : m ≤ r := by
  choose i b h using x.2
  have hi : Function.Injective i := by
    intro j k e
    have hj := h j
    rw [e,h k] at hj
    exact (Prod.mk.inj (Option.some.inj hj)).1.symm
  simpa using Fintype.card_le_of_injective i hi

@[simp] theorem count_zero (r : ℕ) : count r 0 = 1 := by
  have h : Unique (Placement r 0) :=
    ⟨⟨⟨fun _ => none, fun j => Fin.elim0 j⟩⟩, fun x => by
      apply Subtype.ext
      funext i
      cases he : x.val i with
      | none => rfl
      | some t => exact Fin.elim0 t.1⟩
  simp [count, Fintype.card_unique]

theorem count_eq_zero (h : r < m) : count r m = 0 := by
  have : IsEmpty (Placement r m) := ⟨fun x => h.not_ge x.bound⟩
  simp [count]

private def skip (j : Fin (m+1)) : Option (Fin m × Bool) → Option (Fin (m+1) × Bool) :=
  Option.map (fun z => (j.succAbove z.1,z.2))

private theorem skip_inj (j : Fin (m+1)) : Function.Injective (skip j) := by
  rintro (_ | ⟨a,b⟩) (_ | ⟨c,d⟩) <;> simp [skip]

private theorem skip_avoids (j : Fin (m+1)) (b : Bool) (t : Option (Fin m × Bool)) :
    skip j t ≠ some (j,b) := by
  rcases t with _ | ⟨k,d⟩ <;> simp [skip,Fin.succAbove_ne]

private def insert : ((Option (Fin (m+1) × Bool) × Placement r (m+1)) ⊕
    ((Fin (m+1) × Bool) × Placement r m)) → Placement (r+1) (m+1)
  | .inl (z,x) => ⟨Fin.cons z x.val, by
      intro j
      obtain ⟨i,b,h⟩ := x.2 j
      exact ⟨i.succ,b,by rw [Fin.cons_succ,h]⟩⟩
  | .inr ((k,c),x) => ⟨Fin.cons (some (k,c)) (fun i => skip k (x.val i)), by
      intro j
      by_cases hj : j = k
      · exact ⟨0,c,by rw [Fin.cons_zero,hj]⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨i,b,h⟩ := x.2 l
      exact ⟨i.succ,b,by rw [Fin.cons_succ,h]; rfl⟩⟩

private theorem insert_ne (z : Option (Fin (m+1) × Bool)) (x : Placement r (m+1))
    (k : Fin (m+1)) (b : Bool) (y : Placement r m) :
    insert (.inl (z,x)) ≠ insert (.inr ((k,b),y)) := by
  intro e
  obtain ⟨i,c,hi⟩ := x.2 k
  have h := congrArg (fun t : Placement (r+1) (m+1) => t.val i.succ) e
  simp only [insert,Fin.cons_succ,hi] at h
  exact skip_avoids k c _ h.symm

private theorem insert_inj : Function.Injective (insert (r := r) (m := m)) := by
  rintro (⟨z,x⟩ | ⟨⟨k,b⟩,x⟩) (⟨t,y⟩ | ⟨⟨l,c⟩,y⟩) e
  · have h := congrArg (fun u : Placement (r+1) (m+1) => u.val 0) e
    simp only [insert,Fin.cons_zero] at h
    have h' : x = y := by
      apply Subtype.ext
      funext i
      simpa only [insert,Fin.cons_succ] using
        congrArg (fun u : Placement (r+1) (m+1) => u.val i.succ) e
    rw [h,h']
  · exact (insert_ne z x l c y e).elim
  · exact (insert_ne t y k b x e.symm).elim
  · have h := congrArg (fun u : Placement (r+1) (m+1) => u.val 0) e
    simp only [insert,Fin.cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have h' : x = y := by
      apply Subtype.ext
      funext i
      apply skip_inj k
      simpa only [insert,Fin.cons_succ] using
        congrArg (fun u : Placement (r+1) (m+1) => u.val i.succ) e
    rw [h']

private theorem insert_surj : Function.Surjective (insert (r := r) (m := m)) := by
  intro x
  by_cases h : ∀ j, ∃ i : Fin r, ∃ b, x.val i.succ = some (j,b)
  · refine ⟨.inl (x.val 0,⟨fun i => x.val i.succ,h⟩),?_⟩
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [insert]
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,b,hb⟩ := x.2 j
  have hz : x.val 0 = some (j,b) := by
    cases i using Fin.cases with
    | zero => exact hb
    | succ i => exact (hj i b hb).elim
  have ht (i : Fin r) : ∃ z, skip j z = x.val i.succ := by
    cases he : x.val i.succ with
    | none => exact ⟨none,rfl⟩
    | some t =>
      obtain ⟨l,c⟩ := t
      have hn : l ≠ j := by rintro rfl; exact hj i c he
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hn
      exact ⟨some (k,c),rfl⟩
  choose z hz' using ht
  have hc (k : Fin m) : ∃ i c, z i = some (k,c) := by
    obtain ⟨i,c,he⟩ := x.2 (j.succAbove k)
    cases i using Fin.cases with
    | zero => rw [hz] at he; exact (Fin.ne_succAbove j k (Prod.mk.inj (Option.some.inj he)).1).elim
    | succ i =>
      refine ⟨i,c,skip_inj j ?_⟩
      rw [hz',he]
      rfl
  refine ⟨.inr ((j,b),⟨z,hc⟩),?_⟩
  apply Subtype.ext
  funext i
  cases i using Fin.cases <;> simp [insert,hz,hz']

theorem count_succ (r m : ℕ) :
    count (r+1) (m+1) = (2 * (m+1:ℂ) + 1) * count r (m+1) +
      2 * (m+1:ℂ) * count r m := by
  unfold count
  rw [← Fintype.card_congr (Equiv.ofBijective insert ⟨insert_inj,insert_surj⟩)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem partial_sum (r n : ℕ) :
    ∑ m ∈ range (n+1), (-1 : ℂ)^m * count (r+1) m =
      -(∑ m ∈ range n, (-1 : ℂ)^m * count r m) + (-1 : ℂ)^n * (2*n+1) * count r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, count_succ, pow_succ, Nat.cast_succ]
    ring

theorem alternating (r : ℕ) :
    ∑ m ∈ range (r+1), (-1 : ℂ)^m * count r m = (-1 : ℂ)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [partial_sum, ih, count_eq_zero (Nat.lt_succ_self r),pow_succ]
    ring

end Placement
end Langlands.Endoscopy.TwistedAubert
