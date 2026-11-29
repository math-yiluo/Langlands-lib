import Langlands.Representation.Archimedean.RealLeviBump

/-! # Testing prefix dominance by increasing Levi gap weights -/

noncomputable section

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealLeviChart

namespace RealTiePrefixOrder

/-- The sum of all positions before the specified endpoint. -/
def prefixSum {n : ℕ} (t : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n)).filter (fun p => p.val < k), t p

private theorem prefixSum_sub {n : ℕ} (d e : Fin n → ℝ) (k : ℕ) :
    prefixSum (fun p => d p - e p) k = prefixSum d k - prefixSum e k := by
  simp only [prefixSum, Finset.sum_sub_distrib]

private theorem prefixSum_eq_sum {n : ℕ} (t : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    prefixSum t k = ∑ p, t p := by
  unfold prefixSum
  rw [Finset.filter_true_of_mem fun p _ => p.isLt.trans_le hk]

/-- Subtracting consecutive prefixes recovers the entry at that position. -/
theorem prefixSum_succ {n : ℕ} (t : Fin n → ℝ) (p : Fin n) :
    prefixSum t (p.val + 1) = prefixSum t p.val + t p := by
  classical
  have hset : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < p.val + 1) =
      insert p (Finset.univ.filter (fun i : Fin n => i.val < p.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases (Nat.le_of_lt_succ h).lt_or_eq with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hi) <;> omega
  unfold prefixSum
  rw [hset, Finset.sum_insert (by simp), add_comm]

private theorem prefix_nonneg_between {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ p : Fin n, a ≤ p.val → p.val < b → 0 ≤ f p) : prefixSum f a ≤ prefixSum f b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans_le hab⟩
  · intro p hp hpa
    have ha : a ≤ p.val := by
      by_contra! h
      exact hpa (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact hf p ha (Finset.mem_filter.mp hp).2

private theorem prefix_nonpos_between {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ p : Fin n, a ≤ p.val → p.val < b → f p ≤ 0) : prefixSum f b ≤ prefixSum f a := by
  have h := prefix_nonneg_between (fun p => -f p) hab fun p hp hq => neg_nonneg.mpr (hf p hp hq)
  simpa only [prefixSum, Finset.sum_neg_distrib, neg_le_neg_iff] using h

/-- With matching totals, the inequalities given by arbitrary nonnegative integer gaps at a
single cut force the prefix inequality at that cut. -/
theorem prefix_le_of_gaps {n : ℕ} (w d e : Fin n → ℝ) (k : ℕ)
    (ht : (∑ p, e p) = ∑ p, d p)
    (hgap : ∀ m : ℕ, (∑ p : Fin n, (w p + if k ≤ p.val then (m : ℝ) else 0) *
      (d p - e p)) ≤ 0) : prefixSum e k ≤ prefixSum d k := by
  let f : Fin n → ℝ := fun p => d p - e p
  let T : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Fin n => k ≤ p.val), f p
  let A : ℝ := ∑ p, w p * f p
  have hT : prefixSum f k + T = 0 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun p => p.val < k) f
    simp only [not_lt] at h
    exact h.trans (by simp only [f, Finset.sum_sub_distrib, ht, sub_self])
  by_contra! hk
  have ht₀ : 0 < T := by rw [prefixSum_sub] at hT; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (-A / T)
  have hm' : -A < (m : ℝ) * T := (div_lt_iff₀ ht₀).mp hm
  have he : (∑ p : Fin n, (w p + if k ≤ p.val then (m : ℝ) else 0) * f p) = A + (m : ℝ) * T := by
    simp only [add_mul, Finset.sum_add_distrib, A, add_right_inj, T, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have h := hgap m
  change (∑ p : Fin n, (w p + if k ≤ p.val then (m : ℝ) else 0) * f p) ≤ 0 at h
  rw [he] at h
  linarith

private theorem end_class_eq_start {c : ℕ} (sz : Fin c → ℕ) (i : Fin c) :
    start sz (i.val + 1) = start sz i + sz i := by
  rw [start, start, Finset.sum_range_succ, dite_eq_left i.isLt]

private theorem start_last {c : ℕ} (sz : Fin c → ℕ) : start sz c = ∑ j, sz j := by
  unfold start
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < c then sz ⟨i, h⟩ else 0) c]
  exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt

private theorem cls_eq_of_interval {c : ℕ} (sz : Fin c → ℕ) (i : Fin c) (p : Fin (∑ j, sz j))
    (ha : start sz i ≤ p.val) (hb : p.val < start sz i + sz i) : cls sz p = i := by
  let q : Fin (sz i) := ⟨p.val - start sz i, by omega⟩
  have h : pos sz i q = p := by
    apply Fin.ext
    rw [val_pos]
    change start sz i + (p.val - start sz i) = p.val
    omega
  rw [← h, cls_pos]

/-- For a sequence constant on each Levi class and a decreasing comparison sequence with
the same total, the inequalities at every class start imply all prefix inequalities. -/
def RealTiePrefixOrderStatement : Prop :=
  ∀ (c : ℕ) (sz : Fin c → ℕ) (d e : Fin (∑ j, sz j) → ℝ),
    Antitone d → (∀ p q, cls sz p = cls sz q → e p = e q) →
    (∑ p, e p) = (∑ p, d p) →
    (∀ i : Fin c, prefixSum e (start sz i) ≤ prefixSum d (start sz i)) →
    ∀ k : ℕ, prefixSum e k ≤ prefixSum d k

theorem realTiePrefixOrder : RealTiePrefixOrderStatement := by
  intro c sz d e hd he ht hbound k
  by_cases hk : k < ∑ j, sz j
  · let p : Fin (∑ j, sz j) := ⟨k, hk⟩
    let i := cls sz p
    obtain ⟨a, ha⟩ := pos_cls sz p
    have hp : k = start sz i + a.val := by rw [← val_pos, ha]
    have hia : start sz i ≤ k := by omega
    have hib : k < start sz i + sz i := by have := a.isLt; change a.val < sz i at this; omega
    let f : Fin (∑ j, sz j) → ℝ := fun q => e q - d q
    have hleft : prefixSum f (start sz i) ≤ 0 := by rw [prefixSum_sub]; linarith [hbound i]
    have hright : prefixSum f (start sz (i.val + 1)) ≤ 0 := by
      by_cases hi : i.val + 1 < c
      · rw [prefixSum_sub e d, sub_nonpos]
        exact hbound ⟨i.val + 1, hi⟩
      · have hic : i.val + 1 = c := by have := i.isLt; omega
        rw [prefixSum_sub, hic, start_last, prefixSum_eq_sum e le_rfl, prefixSum_eq_sum d le_rfl, ht,
          sub_self]
    have hf : prefixSum f k ≤ 0 := by
      by_cases h : e p ≤ d p
      · refine (prefix_nonpos_between f hia fun q hqa hqk => ?_).trans hleft
        have hq := cls_eq_of_interval sz i q hqa (hqk.trans hib)
        have hqd : d p ≤ d q := hd (Fin.mk_le_mk.mpr hqk.le)
        have hqe : e q = e p := he q p hq
        change e q - d q ≤ 0
        linarith
      · refine (prefix_nonneg_between f (by rw [end_class_eq_start]; exact hib.le)
          fun q hqk hqb => ?_).trans hright
        rw [end_class_eq_start] at hqb
        have hq := cls_eq_of_interval sz i q (hia.trans hqk) hqb
        have hqd : d q ≤ d p := hd (Fin.mk_le_mk.mpr hqk)
        have hqe : e q = e p := he q p hq
        change 0 ≤ e q - d q
        linarith [lt_of_not_ge h]
    rwa [prefixSum_sub, sub_nonpos] at hf
  · rw [prefixSum_eq_sum e (not_lt.mp hk), prefixSum_eq_sum d (not_lt.mp hk), ht]

end RealTiePrefixOrder

end Langlands.Archimedean
