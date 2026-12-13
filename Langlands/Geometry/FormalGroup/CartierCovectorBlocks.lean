import Langlands.Geometry.FormalGroup.CartierCovectorLimits
import Mathlib.RingTheory.WittVector.InitTail

/-! # Consecutive blocks in full covectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries
open WittCovector

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

/-- The covector supported in position `j` with series entry `r`. -/
def spike (j : ℕ) (r : C p k) : Full p (C p k) :=
  ⟨fun i => if i = j then r else 0, ⟨⟨⊥, j+1, 0, by simp⟩, fun i hi => by
    change j+1 ≤ i at hi
    change (if i = j then r else 0) ∈ (⊥ : Ideal (C p k))
    rw [ite_eq_right (show i ≠ j by omega)]
    exact Ideal.zero_mem _⟩⟩

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
@[simp] theorem spike_coeff (j : ℕ) (r : C p k) (i : ℕ) :
    (spike j r).coeff i = if i = j then r else 0 := rfl

/-- A consecutive list of single-entry terms, summed in the covector group. -/
def block (b n : ℕ) (r : ℕ → C p k) : Full p (C p k) :=
  ∑ i ∈ Finset.range n, spike (b+i) (r i)

private theorem spike_lift (B j : ℕ) (r : C p k) (hj : j ≤ B) :
    reverseWindow k B (WittVector.mk p (fun i => if i + j = B then r else 0)) = spike j r := by
  apply Full.ext
  intro i
  rw [reverseWindow_coeff, WittVector.coeff_mk, spike_coeff]
  split_ifs <;> first | rfl | omega

omit [CharP k p] [PerfectRing k p] in
private theorem vector_sum (B b n : ℕ) (r : ℕ → C p k) (l : ℕ) :
    (∑ i ∈ Finset.range n, WittVector.mk p (fun t => if t + (b+i) = B then r i else 0)).coeff l =
      ∑ i ∈ Finset.range n, if l + (b+i) = B then r i else 0 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, WittVector.coeff_add_of_disjoint]
    · rw [ih, WittVector.coeff_mk]
    intro i
    rw [ih, WittVector.coeff_mk]
    split
    · left
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
    · exact Or.inr rfl

theorem block_coeff (b n : ℕ) (r : ℕ → C p k) (j : ℕ) :
    (block b n r).coeff j = if b ≤ j ∧ j < b+n then r (j-b) else 0 := by
  let B := b+n
  have h : block b n r = reverseWindow k B (∑ i ∈ Finset.range n,
      WittVector.mk p (fun t => if t + (b+i) = B then r i else 0)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => (spike_lift B (b+i) (r i) ?_).symm
    rw [Finset.mem_range] at hi
    omega
  rw [h, reverseWindow_coeff, vector_sum]
  split
  · split
    · rw [Finset.sum_eq_single (j-b)]
      · rw [ite_eq_left (by omega)]
      · intro i _ hi
        exact ite_eq_right (by omega)
      · intro hmem
        rw [Finset.mem_range] at hmem
        omega
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_right (by omega)
  · rw [ite_eq_right (by omega)]

private def indicator (k : Type u) [Field k] (b j : ℕ) : stable k :=
  ⟨fun n => if b ≤ j ∧ j < b+n then 1 else 0, if b ≤ j then 1 else 0,
    j+1, fun n hn => by simp [show j < b+n by omega]⟩

omit [CharP k p] [PerfectRing k p] in
private theorem evaluate_indicator (b j n : ℕ) :
    evaluate p k n (algebraMap (stable k) (Family p k) (indicator k b j)) =
      if b ≤ j ∧ j < b+n then 1 else 0 := by
  apply ext
  intro q
  rw [coeff_evaluate, coeff_algebraMap]
  by_cases h : q = 0
  · rw [ite_eq_left h]
    change (if b ≤ j ∧ j < b+n then (1 : k) else 0) = _
    split <;> simp [h]
  · rw [ite_eq_right h]
    change (0 : k) = _
    split <;> simp [h]

/-- Growing blocks with a common nilpotent factor converge as full covectors. -/
theorem converges_block (b : ℕ) (x : C p k) (hx : IsNilpotent x) (r : ℕ → C p k) :
    ∃ z, Converges (fun n => block b n (fun i => x * r i)) z := by
  have hnil := hx.map (fixed p k)
  obtain ⟨d, hd⟩ := hnil
  let I := Ideal.span ({fixed p k x} : Set (Family p k))
  have hI : I ^ (d+1) = ⊥ := by
    unfold I
    rw [Ideal.span_singleton_pow, pow_succ, hd, zero_mul, Ideal.span_singleton_eq_bot]
  let y : Full p (Family p k) :=
    ⟨fun j => fixed p k x * (fixed p k (r (j-b)) *
      algebraMap (stable k) (Family p k) (indicator k b j)),
      ⟨⟨I, 0, d, hI⟩, fun j _ => Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_singleton _))⟩⟩
  refine ⟨_, y, fun n => ?_, rfl⟩
  apply Full.ext
  intro j
  rw [Full.map_coeff, block_coeff]
  change evaluate p k n (fixed p k x * (fixed p k (r (j-b)) *
      algebraMap (stable k) (Family p k) (indicator k b j))) = _
  rw [map_mul, map_mul, evaluate_fixed, evaluate_fixed, evaluate_indicator]
  split <;> simp

/-- A finite sum of convergent sequences of covectors admits a limit. -/
theorem converges_sum (s : ℕ → ℕ → Full p (C p k)) (m : ℕ)
    (hs : ∀ i < m, ∃ z, Converges (s i) z) :
    ∃ z, Converges (fun n => ∑ i ∈ Finset.range m, s i n) z := by
  induction m with
  | zero =>
    refine ⟨0, 0, fun n => ?_, map_zero _⟩
    simp
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih fun i hi => hs i (by omega)
    obtain ⟨y, hy⟩ := hs m (by omega)
    exact ⟨x+y, by simpa only [Finset.sum_range_succ] using hx.add hy⟩

end Langlands.DieudonneCovectors.CartierSeries
