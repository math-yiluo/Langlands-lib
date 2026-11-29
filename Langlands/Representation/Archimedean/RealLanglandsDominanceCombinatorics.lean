import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealTieClasses

/-!
# Combinatorics of the Langlands exponent lists

For a list `ds` of real blocks, the list `realLanglandsExponentList ds` repeats the real
exponent of each block by its rank. Its entry at the position `l` is
`realPositionBlockExponent ds l`, so its initial sums are the sums of the position block
exponents over `Finset.range k`.

The main result `prefix_le_of_boundaries` is a concavity argument. Let `a` and `b` be weakly
decreasing on the positions `0, …, N - 1`, with equal sums over all positions. If the initial
sums of `a` are at most those of `b` at the positions `k` where `a` drops, then this holds for
every initial sum. Between two consecutive drops `a` is constant, so the difference of the
initial sums has decreasing increments there.

`realLanglandsStrictlyBelow_of` packages this for two lists of real blocks.
-/

noncomputable section

open Finset

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean RealInducedStandardBound

namespace RealLanglandsDominance

/-! ## Initial sums of a list -/

/-- The sum of the first `k` entries of a list of reals is the sum of its entries at the
positions `l < k`, with `0` past the end. -/
theorem sum_take_eq_sum_range (L : List ℝ) :
    ∀ k : ℕ, (L.take k).sum = ∑ l ∈ range k, L.getD l 0 := by
  induction L with
  | nil => intro k; simp
  | cons x L ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, List.sum_cons, ih k, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-! ## The exponent list and the position block exponents -/

theorem realLanglandsExponentList_cons (b : RealBlock) (ds : List RealBlock) :
    realLanglandsExponentList (b :: ds) =
      List.replicate b.rank (realBlockExponent b) ++ realLanglandsExponentList ds := by
  simp [realLanglandsExponentList]

theorem realLanglandsExponentList_length :
    ∀ ds : List RealBlock, (realLanglandsExponentList ds).length = realRank ds
  | [] => rfl
  | b :: ds => by
      rw [realLanglandsExponentList_cons, List.length_append, List.length_replicate,
        realLanglandsExponentList_length ds, realRank_cons]

/-- The entry of the exponent list at the position `l` is the position block exponent. -/
theorem getD_realLanglandsExponentList :
    ∀ (ds : List RealBlock) (l : ℕ),
      (realLanglandsExponentList ds).getD l 0 = realPositionBlockExponent ds l
  | [], l => by simp [realLanglandsExponentList, realPositionBlockExponent]
  | .character d :: ds, 0 => by
      simp [realLanglandsExponentList_cons, RealBlock.rank, realBlockExponent,
        realPositionBlockExponent]
  | .character d :: ds, l + 1 => by
      rw [realLanglandsExponentList_cons]
      simp only [RealBlock.rank, List.replicate_one, List.singleton_append, List.getD_cons_succ]
      rw [getD_realLanglandsExponentList ds l]
      rfl
  | .induced d :: ds, 0 => by
      simp [realLanglandsExponentList_cons, RealBlock.rank, realBlockExponent,
        realPositionBlockExponent]
  | .induced d :: ds, 1 => by
      simp [realLanglandsExponentList_cons, RealBlock.rank, realBlockExponent,
        realPositionBlockExponent, List.replicate_succ]
  | .induced d :: ds, l + 2 => by
      rw [realLanglandsExponentList_cons]
      simp only [RealBlock.rank, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.getD_cons_succ]
      rw [getD_realLanglandsExponentList ds l]
      rfl

/-- The initial sums of the exponent list are sums of position block exponents. -/
theorem sum_take_realLanglandsExponentList (ds : List RealBlock) (k : ℕ) :
    ((realLanglandsExponentList ds).take k).sum =
      ∑ l ∈ range k, realPositionBlockExponent ds l := by
  rw [sum_take_eq_sum_range]
  exact sum_congr rfl fun l _ => getD_realLanglandsExponentList ds l

theorem realPositionBlockExponent_eq_zero :
    ∀ (ds : List RealBlock) (l : ℕ), realRank ds ≤ l → realPositionBlockExponent ds l = 0 := by
  intro ds l hl
  rw [← getD_realLanglandsExponentList]
  rw [← realLanglandsExponentList_length] at hl
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

/-- In a Langlands-ordered list the position block exponents weakly decrease. -/
theorem realPositionBlockExponent_anti :
    ∀ (ds : List RealBlock), IsRealLanglandsOrdered ds →
      ∀ p q : ℕ, p ≤ q → q < realRank ds →
        realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p
  | [], _, p, q, _, hq => by simp [realRank] at hq
  | b :: ds, hord, p, q, hpq, hq => by
      obtain ⟨hb, hds⟩ := List.pairwise_cons.mp hord
      -- the block exponent at the positions of `b`, and the shifted exponents of `ds`
      have hhead : ∀ l, l < b.rank → realPositionBlockExponent (b :: ds) l = realBlockExponent b := by
        intro l hl
        cases b with
        | character d =>
          simp only [RealBlock.rank] at hl
          obtain rfl : l = 0 := by omega
          rfl
        | induced d =>
          simp only [RealBlock.rank] at hl
          rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> rfl
      have htail : ∀ l, realPositionBlockExponent (b :: ds) (l + b.rank) =
          realPositionBlockExponent ds l := by
        intro l
        cases b with
        | character d => rfl
        | induced d => rfl
      rw [realRank_cons] at hq
      by_cases hqb : q < b.rank
      · rw [hhead q hqb, hhead p (lt_of_le_of_lt hpq hqb)]
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + b.rank := ⟨q - b.rank, by omega⟩
        rw [htail]
        obtain ⟨x, hx, ex⟩ := RealTieClasses.exists_mem_realPositionBlockExponent ds q' (by omega)
        by_cases hpb : p < b.rank
        · rw [hhead p hpb, ex]
          exact hb x hx
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + b.rank := ⟨p - b.rank, by omega⟩
          rw [htail]
          exact realPositionBlockExponent_anti ds hds p' q' (by omega) (by omega)

/-! ## The concavity argument -/

/-- A position `k` where the weakly decreasing function `a` drops, or one of the two ends. -/
def IsDrop (N : ℕ) (a : ℕ → ℝ) (k : ℕ) : Prop :=
  k = 0 ∨ k = N ∨ (0 < k ∧ k < N ∧ a k < a (k - 1))

/-- **Concavity.** Let `a` and `b` weakly decrease on the positions below `N`, with equal sums
over these positions. If the initial sums of `a` are at most those of `b` at every drop of `a`,
then they are at most those of `b` for every `k ≤ N`. -/
theorem prefix_le_of_boundaries {N : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ p q, p ≤ q → q < N → a q ≤ a p) (hb : ∀ p q, p ≤ q → q < N → b q ≤ b p)
    (htot : ∑ l ∈ range N, a l = ∑ l ∈ range N, b l)
    (hbnd : ∀ k, 0 < k → k < N → a k < a (k - 1) →
      ∑ l ∈ range k, a l ≤ ∑ l ∈ range k, b l) :
    ∀ k ≤ N, ∑ l ∈ range k, a l ≤ ∑ l ∈ range k, b l := by
  classical
  -- the difference of the initial sums
  set D : ℕ → ℝ := fun k => ∑ l ∈ range k, (b l - a l) with hD
  have hDk : ∀ k, D k = ∑ l ∈ range k, b l - ∑ l ∈ range k, a l := fun k => by
    simp only [hD, sum_sub_distrib]
  suffices h : ∀ k ≤ N, 0 ≤ D k by
    intro k hk
    have := h k hk
    rw [hDk] at this
    linarith
  have hdrop : ∀ k, IsDrop N a k → 0 ≤ D k := by
    rintro k (rfl | rfl | ⟨h0, hN, hlt⟩)
    · simp [hD]
    · rw [hDk, htot, sub_self]
    · have := hbnd k h0 hN hlt
      rw [hDk]
      linarith
  intro k hk
  -- the last drop at or before `k` and the first drop at or after `k`
  have hex : ∃ m, k ≤ m ∧ IsDrop N a m := ⟨N, hk, Or.inr (Or.inl rfl)⟩
  set j := Nat.find hex with hj
  have hjk : k ≤ j := (Nat.find_spec hex).1
  have hjd : IsDrop N a j := (Nat.find_spec hex).2
  have hjmin : ∀ m, k ≤ m → m < j → ¬ IsDrop N a m := fun m hkm hmj hm =>
    Nat.find_min hex hmj ⟨hkm, hm⟩
  have hjN : j ≤ N := Nat.find_min' hex ⟨hk, Or.inr (Or.inl rfl)⟩
  set i := Nat.findGreatest (fun m => IsDrop N a m) k with hi
  have hid : IsDrop N a i :=
    Nat.findGreatest_spec (P := fun m => IsDrop N a m) (Nat.zero_le k) (Or.inl rfl)
  have hik : i ≤ k := Nat.findGreatest_le k
  have himax : ∀ m, i < m → m ≤ k → ¬ IsDrop N a m := fun m him hmk =>
    Nat.findGreatest_is_greatest him hmk
  -- `a` is constant on `[i, j)`
  have hnodrop : ∀ m, i < m → m < j → ¬ IsDrop N a m := by
    intro m him hmj
    rcases le_or_gt m k with hmk | hmk
    · exact himax m him hmk
    · exact hjmin m hmk.le hmj
  have hconst : ∀ l, i ≤ l → l < j → a l = a i := by
    intro l hil hlj
    induction l, hil using Nat.le_induction with
    | base => rfl
    | succ l hil ih =>
      have hnd := hnodrop (l + 1) (by omega) hlj
      have hle : a (l + 1) ≤ a l := ha l (l + 1) (by omega) (by omega)
      have hge : ¬ a (l + 1) < a l := by
        intro hlt
        exact hnd (Or.inr (Or.inr ⟨by omega, by omega, by simpa using hlt⟩))
      rw [← ih (by omega)]
      linarith [not_lt.mp hge]
  have hsplit : ∀ x y, x ≤ y → D y = D x + ∑ l ∈ Ico x y, (b l - a l) := by
    intro x y hxy
    simp only [hD]
    rw [← sum_range_add_sum_Ico _ hxy]
  rcases eq_or_lt_of_le hik with hik' | hik'
  · rw [← hik']
    exact hdrop i hid
  rcases eq_or_lt_of_le hjk with hjk' | hjk'
  · rw [hjk']
    exact hdrop j hjd
  -- now `i < k < j`
  by_cases hcase : a i ≤ b (k - 1)
  · rw [hsplit i k hik]
    have : 0 ≤ ∑ l ∈ Ico i k, (b l - a l) := by
      refine sum_nonneg fun l hl => ?_
      rw [mem_Ico] at hl
      rw [hconst l hl.1 (by omega)]
      have := hb l (k - 1) (by omega) (by omega)
      linarith
    linarith [hdrop i hid]
  · push Not at hcase
    have h2 := hsplit k j hjk
    have : ∑ l ∈ Ico k j, (b l - a l) ≤ 0 := by
      refine sum_nonpos fun l hl => ?_
      rw [mem_Ico] at hl
      rw [hconst l (by omega) hl.2]
      have := hb (k - 1) l (by omega) (by omega)
      linarith
    linarith [hdrop j hjd]

/-- If all initial sums of `a` and `b` up to `N` agree, then `a` and `b` agree below `N`. -/
theorem eq_of_prefix_eq {N : ℕ} {a b : ℕ → ℝ}
    (h : ∀ k ≤ N, ∑ l ∈ range k, a l = ∑ l ∈ range k, b l) : ∀ l < N, a l = b l := by
  intro l hl
  have h1 := h (l + 1) hl
  have h0 := h l hl.le
  rw [sum_range_succ, sum_range_succ, h0] at h1
  linarith

/-! ## Strict dominance of two lists -/

/-- **Strict dominance from the position block exponents.** Let `ds` and `es` have rank `n`.
Suppose the sums of their position block exponents over all positions agree, every initial sum
for `es` is at most that for `ds`, and the position block exponents do not all agree. Then
`RealLanglandsStrictlyBelow es ds`. -/
theorem realLanglandsStrictlyBelow_of {n : ℕ} {ds es : List RealBlock}
    (hds : realRank ds = n) (hes : realRank es = n)
    (htot : ∑ l ∈ range n, realPositionBlockExponent es l =
      ∑ l ∈ range n, realPositionBlockExponent ds l)
    (hle : ∀ k ≤ n, ∑ l ∈ range k, realPositionBlockExponent es l ≤
      ∑ l ∈ range k, realPositionBlockExponent ds l)
    (hne : ¬ ∀ l < n, realPositionBlockExponent es l = realPositionBlockExponent ds l) :
    RealLanglandsStrictlyBelow es ds := by
  -- beyond `n` the initial sums are the totals
  have hfar : ∀ (xs : List RealBlock), realRank xs = n → ∀ k, n ≤ k →
      ∑ l ∈ range k, realPositionBlockExponent xs l =
        ∑ l ∈ range n, realPositionBlockExponent xs l := by
    intro xs hxs k hk
    rw [← sum_range_add_sum_Ico _ hk]
    have : ∑ l ∈ Ico n k, realPositionBlockExponent xs l = 0 :=
      sum_eq_zero fun l hl =>
        realPositionBlockExponent_eq_zero xs l (by rw [hxs]; exact (mem_Ico.mp hl).1)
    rw [this, add_zero]
  have hlen : ∀ (xs : List RealBlock), realRank xs = n →
      (realLanglandsExponentList xs).sum = ∑ l ∈ range n, realPositionBlockExponent xs l := by
    intro xs hxs
    rw [← sum_take_realLanglandsExponentList, List.take_of_length_le]
    rw [realLanglandsExponentList_length, hxs]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen es hes, hlen ds hds, htot]
  · intro k
    rw [sum_take_realLanglandsExponentList, sum_take_realLanglandsExponentList]
    rcases le_or_gt k n with hk | hk
    · exact hle k hk
    · rw [hfar es hes k hk.le, hfar ds hds k hk.le, htot]
  · by_contra hcon
    push Not at hcon
    apply hne
    refine eq_of_prefix_eq fun k hk => le_antisymm (hle k hk) ?_
    have := hcon k
    rwa [sum_take_realLanglandsExponentList, sum_take_realLanglandsExponentList] at this

end RealLanglandsDominance

end Langlands.Archimedean
