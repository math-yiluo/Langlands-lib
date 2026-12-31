import Langlands.Stabilization.Descent.DescentRank

/-! # Proof of the simple rank inequalities and their equality cases -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent
open Nonstandard.Bound

namespace DescentRank

-- Combine the d copies into a single rank before comparing with the host.
private theorem copiesB {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    d * (Kind.BC n).cost ≤ (Kind.BC (d * n)).cost ∧
      (d * (Kind.BC n).cost = (Kind.BC (d * n)).cost ↔ d = 1) := by
  by_cases h : d = 1
  · simp [h]
  have h1 : 2 ≤ d := by omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hl : (2 + a) * (Kind.BC (2 + b)).cost < (Kind.BC ((2 + a) * (2 + b))).cost := by
    unfold Kind.cost
    ring_nf
    omega
  exact ⟨hl.le, iff_of_false hl.ne h⟩

private theorem odd {d n m : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (hm : d * n ≤ m) :
    d * (Kind.CB n).cost ≤ (Shape.oddA m).dim ∧
      (d * (Kind.CB n).cost = (Shape.oddA m).dim ↔ d = 1 ∧ m = n) := by
  by_cases h : d = 1 ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h
    simp [Kind.cost, Shape.dim]
  have hl : d * (Kind.CB n).cost < (Shape.oddA m).dim := by
    unfold Kind.cost Shape.dim
    rw [Nat.mul_sub, mul_one]
    rcases (show 1 ≤ d from hd).eq_or_lt with e | e
    · subst d
      simp only [one_mul] at hm ⊢
      have hlt : n < m := by omega
      have : 4 * n^2 < 4 * m^2 := by gcongr
      omega
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d from e)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
  exact ⟨hl.le, iff_of_false hl.ne h⟩

private theorem oddB {n : ℕ} (hn : 2 ≤ n) :
    (Kind.BC n).cost ≤ (Kind.CB n).cost ∧
      ((Kind.BC n).cost = (Kind.CB n).cost ↔ n = 2) := by
  rcases hn.eq_or_lt with h | h
  · subst n
    decide
  · have hlt : (Kind.BC n).cost < (Kind.CB n).cost := by
      simp only [Kind.cost]
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n from h)
      ring_nf
      omega
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne'⟩

private theorem orthogonal {k m : ℕ} (hm : k < m) :
    (Kind.BC k).cost ≤ (Shape.orthogonal m).dim ∧
      ((Kind.BC k).cost = (Shape.orthogonal m).dim ↔ m = k + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ m from hm)
  simp only [Kind.cost, Shape.dim]
  rw [show 2 * (k + 1 + a) - 1 = 2 * k + 1 + 2 * a by omega]
  by_cases ha : a = 0
  · simp [ha]
  ring_nf
  omega

private theorem chain {x y z : ℕ} (h : x ≤ y) (k : y ≤ z) :
    x = z ↔ x = y ∧ y = z := by omega

end DescentRank

open DescentRank

theorem descentRank : DescentRankStatement := by
  intro k H d hd hf
  induction hf with
  | @evenB n m d hn hm =>
    have h := (copiesB hd hn).1
    have hlt : (Kind.BC (d * n)).cost < (Shape.evenA m).dim := by
      simp only [Kind.cost, Shape.dim]
      have hdn : 2 ≤ d * n := hn.trans (Nat.le_mul_of_pos_left n hd)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    exact ⟨h.trans hlt.le, iff_of_false (h.trans_lt hlt).ne (by simp [Full])⟩
  | @oddB n m d hn hm =>
    obtain ⟨h₁, e₁⟩ := DescentRank.oddB hn
    obtain ⟨h₂, e₂⟩ := odd hd hn hm
    have h := Nat.mul_le_mul_left d h₁
    refine ⟨h.trans h₂, ?_⟩
    rw [chain h h₂, Nat.mul_right_inj hd.ne', e₁, e₂, Full]
    tauto
  | @orthogonalB n m d hn _ hm =>
    obtain ⟨h₁, e₁⟩ := copiesB hd hn
    obtain ⟨h₂, e₂⟩ := orthogonal hm
    refine ⟨h₁.trans h₂, ?_⟩
    rw [chain h₁ h₂, e₁, e₂, Full]
    by_cases h : d = 1 <;> simp [h]
  | @exceptionalB n d hn hm =>
    have h := (copiesB hd hn).1
    have hlt : (Kind.BC (d * n)).cost < Shape.exceptional.dim := by
      simp only [Kind.cost, Shape.dim]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right hm 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)) (by decide)
    exact ⟨h.trans hlt.le, iff_of_false (h.trans_lt hlt).ne (by simp [Full])⟩
  | oddC hn hm =>
    exact odd hd (by omega) hm
  | @exceptionalC n d hn hm =>
    have h := (odd hd (by omega : 2 ≤ n) hm).1
    exact ⟨h.trans (by decide), iff_of_false (h.trans_lt (by decide)).ne (by simp [Full])⟩
  | @rankTwo H d _ ih =>
    have he : Full (.CB 2) H ↔ Full (.BC 2) H := by cases H <;> simp [Full]
    rw [he]
    exact ih hd
  | f4 => simp [Full, Kind.cost, Shape.dim]
  | g2 => simp [Full, Kind.cost, Shape.dim]

end Langlands.Stabilization.Descent
