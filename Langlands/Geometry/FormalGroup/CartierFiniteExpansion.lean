import Langlands.Geometry.FormalGroup.CartierCovectorDiagonals
import Batteries.Tactic.OpenPrivate

/-! # Finite matrices in diagonal expansions of Cartier covectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open WittCovector
open private spike_lift from Langlands.Geometry.FormalGroup.CartierCovectorBlocks

namespace Diagonal
variable (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {a b : ℕ → ℕ → k} {n : ℕ}

/-- The nonzero entries are contained in the square of side `n`. -/
def InSquare (a : ℕ → ℕ → k) (n : ℕ) : Prop := ∀ i j, n ≤ i ∨ n ≤ j → a i j = 0

/-- Sum over a square, with covector index `j` and monomial index `i`. -/
def squareSum (a : ℕ → ℕ → k) (n : ℕ) : Full p (C p k) :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, spike j (term p i (a i j))

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private theorem shift_sum {G : Type*} [AddCommMonoid G] {f : ℕ → G}
    (hf : ∀ i ≥ n, f i = 0) {N : ℕ} (hN : n ≤ N) (d : ℕ) :
    ∑ i ∈ Finset.range N, f (d+i) = ∑ i ∈ Finset.range n, if d ≤ i then f i else 0 := by
  let g (i : ℕ) := if d ≤ i then f i else 0
  have he : ∑ i ∈ Finset.range n, g i = ∑ i ∈ Finset.range (d+N), g i := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [g, hf i hi]
  rw [show (∑ i ∈ Finset.range n, if d ≤ i then f i else 0) = _ from he, Finset.sum_range_add]
  have hz : ∑ i ∈ Finset.range d, g i = 0 := Finset.sum_eq_zero fun i hi =>
    ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
  rw [hz, zero_add]
  simp [g]

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
@[simp] private theorem spike_zero (j : ℕ) : spike j (0 : C p k) = 0 := by
  apply Full.ext
  intro i
  simp

omit [PerfectRing k p] in
private theorem diagonal_sum (ha : InSquare a n) {N : ℕ} (hN : n ≤ N) :
    horizontal p a n N + vertical p a n N = squareSum p a n := by
  have hh : horizontal p a n N = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
      if j ≤ i then spike j (term p i (a i j)) else 0 := by
    unfold horizontal ray block
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.add_comm _ j]
    exact shift_sum (f := fun i => spike j (term p i (a i j)))
      (fun i hi => by simp [ha i j (.inl hi)]) hN j
  have hv : vertical p a n N = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i+1 ≤ j then spike j (term p i (a i j)) else 0 := by
    rw [vertical_rows]
    apply Finset.sum_congr rfl
    intro i _
    exact shift_sum (f := fun j => spike j (term p i (a i j)))
      (fun j hj => by simp [ha i j (.inr hj)]) hN (i+1)
  rw [hh, hv, Finset.sum_comm (f := fun i j => if i+1 ≤ j then spike j (term p i (a i j)) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j ≤ i
  · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  rw [ite_eq_right h, ite_eq_left (by omega), zero_add]

theorem Expands.eq_squareSum {z : Full p (C p k)} (hz : Expands p a z) (ha : InSquare a n) :
    z = squareSum p a n := by
  obtain ⟨m, x, y, hm, hx, hy, rfl⟩ := hz
  have hc := hx.add hy
  have hcut : Cut a n := fun i j hi _ => ha i j (.inl hi)
  have hr : ray p a m = ray p a n := by
    funext l t
    apply Full.ext
    intro j
    rw [ray_coeff p hm, ray_coeff p hcut]
  unfold horizontal vertical at hc
  rw [hr] at hc
  apply Full.ext
  intro j
  apply ext
  intro q
  obtain ⟨N, hN⟩ := hc.eventually j q
  rw [← hN (N+n) (by omega), ← diagonal_sum p ha (show n ≤ N+n by omega)]
  rfl

private def rectangle (a : ℕ → ℕ → k) (n m : ℕ) : Full p (C p k) :=
  ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, spike j (term p i (a i j))

private theorem top_coeff (a : ℕ → ℕ → k) (n m : ℕ) :
    (rectangle p a n (m+1)).coeff m = ∑ i ∈ Finset.range n, term p i (a i m) := by
  let w (j i : ℕ) := WittVector.mk p (fun l => if l+j = m then term p i (a i j) else 0)
  have he : rectangle p a n (m+1) = reverseWindow k m
      (∑ j ∈ Finset.range (m+1), ∑ i ∈ Finset.range n, w j i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (spike_lift m j _ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj))).symm
  rw [he, reverseWindow_coeff, ite_eq_left le_rfl, Nat.sub_self]
  change WittVector.constantCoeff _ = _
  rw [map_sum, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega)), map_sum]
  · simp [w, WittVector.constantCoeff_apply]
  intro j _ hj
  rw [map_sum]
  simp [w, WittVector.constantCoeff_apply, hj]

private theorem rectangle_injective {m : ℕ} (h : rectangle p a n m = rectangle p b n m)
    (i j : ℕ) (hi : i < n) (hj : j < m) : a i j = b i j := by
  induction m with
  | zero => omega
  | succ m ih =>
    have he := congrArg (fun z : Full p (C p k) => z.coeff m) h
    simp only [top_coeff] at he
    have hl (t : ℕ) (ht : t < n) : a t m = b t m := by
      have hc := congrArg (fun z : C p k => coeff z (exponent p t)) he
      simp only [coeff_sum, coeff_term, (exponent_anti p).injective.eq_iff] at hc
      simpa [ht] using hc
    by_cases hjm : j = m
    · subst j; exact hl i hi
    refine ih ?_ (by omega)
    unfold rectangle at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j =>
      ∑ i ∈ Finset.range n, spike j (term p i (b i j)))] at h
    have heq : ∑ i ∈ Finset.range n, spike m (term p i (a i m)) =
        ∑ i ∈ Finset.range n, spike m (term p i (b i m)) := by
      exact Finset.sum_congr rfl fun i hi => by rw [hl i (Finset.mem_range.mp hi)]
    rw [heq] at h
    exact add_right_cancel h

theorem squareSum_injective (ha : InSquare a n) (hb : InSquare b n)
    (h : squareSum p a n = squareSum p b n) : a = b := by
  funext i j
  by_cases h' : n ≤ i ∨ n ≤ j
  · rw [ha i j h', hb i j h']
  exact rectangle_injective p (a := a) (b := b) (n := n) (m := n) h i j (by omega) (by omega)

end Diagonal
end Langlands.DieudonneCovectors.CartierSeries
