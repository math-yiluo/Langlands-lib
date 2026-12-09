import Langlands.MathlibBase

/-!
# Majorization and a sum-of-squares bound for integer weights

Integer vectors `ν, l : Fin n → ℤ` with `ν` majorized by `l` (`IsMajorizedBy l ν`: every
sum of `|S|` entries of `ν` is at most the sum of the first `|S|` entries of `l`, with equal
totals) satisfy a sum-of-squares bound: if also `κ` is majorized by `ρ` and `l + ρ` is strictly
decreasing, then `∑ (ν + κ)² ≤ ∑ (l + ρ)²`, with equality only for `ν = l ∘ π`, `κ = ρ ∘ π`
(`sum_sq_le_and_eq_of_isMajorizedBy`, proved by Abel summation).

For a block `A ⊆ Fin n` the block order `BlockPrec A` puts `A` before its complement and keeps
the order of `Fin n` inside each block; `blockRank A i` counts the indices after `i`. For an
injective tuple `y` of index pairs `(a, b)`, `a ∈ A`, `b ∉ A`, the vector `blockRank A - ⟨y⟩`
(`⟨y⟩ = tupleWeight y = ∑ (e_a - e_b)`) is majorized by `blockRank univ`
(`isMajorizedBy_blockRank_sub_tupleWeight`). The file also expands `∑ (μ + ρ^A)²`
(`sum_sq_add_blockRank`) and proves `∑_{a ∈ A} ρ^A_a + ∑_{b ∉ A} ρ^{Aᶜ}_b = ∑_{k < n} k + |A| |Aᶜ|`
(`sum_blockRank_add_sum_blockRank_compl`).
-/

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset

/-! ## Abel summation -/

/-- Abel summation: `∑_{i<k} d_i w_i = ∑_{j<k} D_{j+1} (w_j - w_{j+1}) + D_k w_k`, where
`D_k = ∑_{i<k} d_i`. -/
theorem sum_range_mul_eq_abel (d w : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, d i * w i =
      ∑ j ∈ range k, (∑ i ∈ range (j + 1), d i) * (w j - w (j + 1)) +
        (∑ i ∈ range k, d i) * w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun i => d i * w i), ih,
      sum_range_succ (fun j => (∑ i ∈ range (j + 1), d i) * (w j - w (j + 1))),
      sum_range_succ d k]
    ring

/-- If the partial sums of `d` are nonnegative and the total vanishes, then `∑ d_i w_i ≥ 0` for
`w` nonincreasing on `[0, n)`, with a lower bound by the partial sums when `w` decreases. -/
theorem sum_range_partial_le_sum_mul (n : ℕ) (d w : ℕ → ℤ)
    (hDn : ∑ i ∈ range n, d i = 0) :
    ∑ j ∈ range n, (if j + 1 < n then (∑ i ∈ range (j + 1), d i) * (w j - w (j + 1)) else 0) =
      ∑ i ∈ range n, d i * w i := by
  rw [sum_range_mul_eq_abel, hDn, zero_mul, add_zero]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with h
  · rfl
  · have hj' : j + 1 = n := by
      have := mem_range.mp hj
      omega
    rw [hj', hDn, zero_mul]

theorem sum_mul_nonneg_of_partial (n : ℕ) (d w : ℕ → ℤ)
    (hD : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, d i) (hDn : ∑ i ∈ range n, d i = 0)
    (hw : ∀ j, j + 1 < n → w (j + 1) ≤ w j) :
    0 ≤ ∑ i ∈ range n, d i * w i := by
  rw [← sum_range_partial_le_sum_mul n d w hDn]
  refine sum_nonneg fun j hj => ?_
  split_ifs with h
  · exact mul_nonneg (hD _ h.le) (sub_nonneg.mpr (hw j h))
  · exact le_rfl

theorem eq_zero_of_sum_mul_eq_zero (n : ℕ) (d w : ℕ → ℤ)
    (hD : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, d i) (hDn : ∑ i ∈ range n, d i = 0)
    (hw : ∀ j, j + 1 < n → w (j + 1) < w j) (h0 : ∑ i ∈ range n, d i * w i = 0) :
    ∀ k < n, d k = 0 := by
  have hw' : ∀ j, j + 1 < n → w (j + 1) ≤ w j := fun j hj => (hw j hj).le
  rw [← sum_range_partial_le_sum_mul n d w hDn] at h0
  have hterm := (sum_eq_zero_iff_of_nonneg (fun j hj => by
    split_ifs with h
    · exact mul_nonneg (hD _ h.le) (sub_nonneg.mpr (hw' j h))
    · exact le_rfl)).mp h0
  have hpart : ∀ k ≤ n, ∑ i ∈ range k, d i = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    rcases hk.lt_or_eq with hlt | rfl
    · have h1 := hterm (k - 1) (mem_range.mpr (by omega))
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at h1
      simp only [hlt, ↓reduceIte] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exfalso
        have := hw (k - 1) (by omega)
        rw [hk1] at this
        omega
    · exact hDn
  intro k hk
  have h1 := hpart (k + 1) hk
  rw [sum_range_succ, hpart k hk.le, zero_add] at h1
  exact h1

/-! ## Majorization -/

/-- `ν` is majorized by `l`: for every set `S` of indices the sum of `ν` over `S` is at most
the sum of the first `|S|` entries of `l`, and the totals agree. -/
def IsMajorizedBy {n : ℕ} (l ν : Fin n → ℤ) : Prop :=
  (∀ S : Finset (Fin n), ∑ i ∈ S, ν i ≤ ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < #S), l j) ∧
    ∑ i, ν i = ∑ i, l i

/-- The extension by zero of a function on `Fin n` to `ℕ`. -/
def finExtend {n : ℕ} (f : Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : k < n then f ⟨k, h⟩ else 0

theorem finExtend_val {n : ℕ} (f : Fin n → ℤ) (j : Fin n) : finExtend f j = f j := by
  simp [finExtend, j.2]

theorem sum_range_finExtend {n : ℕ} (f : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ range k, finExtend f i = ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k), f j := by
  have h1 : range k = (range n).filter (· < k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  rw [h1, sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if i < k then finExtend f i else 0),
    sum_filter]
  simp [finExtend_val]

theorem isMajorizedBy_partial {n : ℕ} {l ν : Fin n → ℤ} (hν : IsMajorizedBy l ν)
    (π : Equiv.Perm (Fin n)) :
    (∀ k ≤ n, 0 ≤ ∑ i ∈ range k, finExtend (fun j => l j - ν (π j)) i) ∧
      ∑ i ∈ range n, finExtend (fun j => l j - ν (π j)) i = 0 := by
  constructor
  · intro k hk
    rw [sum_range_finExtend _ hk, sum_sub_distrib, sub_nonneg]
    have h := hν.1 ((univ.filter fun j : Fin n => (j : ℕ) < k).map π.toEmbedding)
    rw [sum_map, card_map, Fin.card_filter_val_lt, min_eq_right hk] at h
    simpa using h
  · rw [sum_range_finExtend _ le_rfl, sum_sub_distrib]
    have hu : univ.filter (fun j : Fin n => (j : ℕ) < n) = univ := by
      ext j; simp
    rw [hu, Equiv.sum_comp π ν, hν.2, sub_self]

/-- The Abel gap: for `ν` majorized by `l` and `w ∘ π` nonincreasing,
`∑ ν_i w_i ≤ ∑ l_j w_{π j}`. -/
theorem sum_mul_le_of_isMajorizedBy {n : ℕ} {l ν : Fin n → ℤ} (hν : IsMajorizedBy l ν)
    (w : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (hw : Antitone (w ∘ π)) :
    ∑ i, ν i * w i ≤ ∑ j, l j * w (π j) := by
  obtain ⟨hD, hDn⟩ := isMajorizedBy_partial hν π
  have hmain := sum_mul_nonneg_of_partial n _ (finExtend fun j => w (π j)) hD hDn
    (fun j hj => by
      have hj' : j < n := by omega
      simp only [finExtend, hj, hj', dite_true]
      exact hw (show (⟨j, by omega⟩ : Fin n) ≤ ⟨j + 1, hj⟩ from Fin.mk_le_mk.mpr (Nat.le_succ j)))
  rw [← Fin.sum_univ_eq_sum_range] at hmain
  simp only [finExtend_val, sub_mul, sum_sub_distrib, sub_nonneg] at hmain
  rw [← Equiv.sum_comp π (fun i => ν i * w i)]
  exact hmain

/-- Equality in the Abel gap for strictly decreasing `w ∘ π` forces `ν ∘ π = l`. -/
theorem eq_of_sum_mul_eq_of_isMajorizedBy {n : ℕ} {l ν : Fin n → ℤ} (hν : IsMajorizedBy l ν)
    (w : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (hw : StrictAnti (w ∘ π))
    (h : ∑ i, ν i * w i = ∑ j, l j * w (π j)) : ∀ j, ν (π j) = l j := by
  obtain ⟨hD, hDn⟩ := isMajorizedBy_partial hν π
  have h0 : ∑ i ∈ range n,
      finExtend (fun j => l j - ν (π j)) i * finExtend (fun j => w (π j)) i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [finExtend_val, sub_mul, sum_sub_distrib]
    rw [← Equiv.sum_comp π (fun i => ν i * w i)] at h
    rw [h, sub_self]
  have hz := eq_zero_of_sum_mul_eq_zero n _ _ hD hDn (fun j hj => by
      have hj' : j < n := by omega
      simp only [finExtend, hj, hj', dite_true]
      exact hw (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
    h0
  intro j
  have := hz j j.2
  rw [finExtend_val] at this
  linarith

/-- **Sum-of-squares bound.** If `ν` is majorized by `l`, `κ` by `ρ`, and `l + ρ` is strictly
decreasing, then `∑ (ν_i + κ_i)² ≤ ∑ (l_i + ρ_i)²`, and equality forces `ν = l ∘ π`,
`κ = ρ ∘ π` for one permutation `π`. -/
theorem sum_sq_le_and_eq_of_isMajorizedBy {n : ℕ} {l ρ ν κ : Fin n → ℤ}
    (hlρ : StrictAnti (l + ρ)) (hν : IsMajorizedBy l ν) (hκ : IsMajorizedBy ρ κ) :
    ∑ i, (ν i + κ i) ^ 2 ≤ ∑ i, (l i + ρ i) ^ 2 ∧
      (∑ i, (ν i + κ i) ^ 2 = ∑ i, (l i + ρ i) ^ 2 →
        ∃ π : Equiv.Perm (Fin n), ν = l ∘ π ∧ κ = ρ ∘ π) := by
  let w : Fin n → ℤ := fun i => ν i + κ i
  let π := Tuple.sort (fun i => -w i)
  have hanti : Antitone (w ∘ π) := by
    intro a b hab
    have := Tuple.monotone_sort (fun i => -w i) hab
    simp only [Function.comp_apply] at this ⊢
    linarith
  have h1 := sum_mul_le_of_isMajorizedBy hν w π hanti
  have h2 := sum_mul_le_of_isMajorizedBy hκ w π hanti
  have hsq : ∑ i, (ν i + κ i) ^ 2 = ∑ i, ν i * w i + ∑ i, κ i * w i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [w]; ring
  have hperm : ∑ j, w (π j) ^ 2 = ∑ i, (ν i + κ i) ^ 2 :=
    Equiv.sum_comp π (fun i => w i ^ 2)
  have hamgm : 2 * ∑ j, (l j + ρ j) * w (π j) + ∑ j, (l j + ρ j - w (π j)) ^ 2 =
      ∑ j, (l j + ρ j) ^ 2 + ∑ j, w (π j) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hsplit : ∑ j, (l j + ρ j) * w (π j) = ∑ j, l j * w (π j) + ∑ j, ρ j * w (π j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have hnn : 0 ≤ ∑ j, (l j + ρ j - w (π j)) ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  refine ⟨by linarith, fun heq => ?_⟩
  have hQ : ∑ j, (l j + ρ j - w (π j)) ^ 2 = 0 := by linarith
  have hwπ : ∀ j, w (π j) = l j + ρ j := by
    intro j
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (l j + ρ j - w (π j)))).mp hQ j
      (mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have hstrict : StrictAnti (w ∘ π) := by
    intro a b hab
    simp only [Function.comp_apply, hwπ]
    exact hlρ hab
  have hν' := eq_of_sum_mul_eq_of_isMajorizedBy hν w π hstrict (by linarith)
  have hκ' := eq_of_sum_mul_eq_of_isMajorizedBy hκ w π hstrict (by linarith)
  refine ⟨π.symm, funext fun i => ?_, funext fun i => ?_⟩
  · simpa using hν' (π.symm i)
  · simpa using hκ' (π.symm i)

/-! ## Block orders -/

/-- The block order on `Fin n` attached to `A`: `i ≺ j` when `i ∈ A` and `j ∉ A`, or when `i`
and `j` lie in the same block (`A` or its complement) and `i < j`. For `A = univ` it is the
usual order. -/
def BlockPrec {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) : Prop :=
  (i ∈ A ∧ j ∉ A) ∨ ((i ∈ A ↔ j ∈ A) ∧ i < j)

instance {n : ℕ} (A : Finset (Fin n)) : DecidableRel (BlockPrec A) := fun i j => by
  unfold BlockPrec; infer_instance

section BlockPrec

variable {n : ℕ} (A : Finset (Fin n))

theorem blockPrec_univ (i j : Fin n) : BlockPrec univ i j ↔ i < j := by
  simp [BlockPrec]

theorem blockPrec_irrefl (i : Fin n) : ¬ BlockPrec A i i := by
  simp [BlockPrec]

theorem blockPrec_asymm {i j : Fin n} (h : BlockPrec A i j) : ¬ BlockPrec A j i := by
  simp only [BlockPrec, Fin.lt_def] at *
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp_all <;> omega

theorem blockPrec_trans {i j k : Fin n} (h₁ : BlockPrec A i j) (h₂ : BlockPrec A j k) :
    BlockPrec A i k := by
  simp only [BlockPrec, Fin.lt_def] at *
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> simp_all <;> omega

theorem blockPrec_total {i j : Fin n} (h : i ≠ j) : BlockPrec A i j ∨ BlockPrec A j i := by
  have h' : (i : ℕ) ≠ j := Fin.val_ne_iff.mpr h
  simp only [BlockPrec, Fin.lt_def]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp_all

theorem blockPrec_of_mem_of_not_mem {i j : Fin n} (hi : i ∈ A) (hj : j ∉ A) : BlockPrec A i j :=
  Or.inl ⟨hi, hj⟩

/-- The rank of `i` in the block order: the number of `j` with `i ≺ j`. -/
def blockRank (i : Fin n) : ℕ := #{j | BlockPrec A i j}

theorem blockRank_univ (i : Fin n) : blockRank univ i = n - 1 - i := by
  rw [blockRank, ← Fin.card_Ioi, ← filter_lt_eq_Ioi]
  congr 1
  ext j
  simp [blockPrec_univ]

theorem blockRank_lt_of_blockPrec {i j : Fin n} (h : BlockPrec A i j) :
    blockRank A j < blockRank A i := by
  refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).mpr ⟨j, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact blockPrec_trans A h hk
  · simpa using h
  · simpa using blockPrec_irrefl A j

theorem blockRank_injective : Function.Injective (blockRank A) := by
  intro i j hij
  by_contra h
  rcases blockPrec_total A h with h' | h'
  · exact (blockRank_lt_of_blockPrec A h').ne' hij
  · exact (blockRank_lt_of_blockPrec A h').ne hij

theorem blockRank_lt (i : Fin n) : blockRank A i < n := by
  calc blockRank A i < #(univ : Finset (Fin n)) := by
        refine card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i, mem_univ _, ?_⟩)
        simpa using blockPrec_irrefl A i
    _ = n := by simp

theorem image_blockRank : univ.image (blockRank A) = range n := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (blockRank_lt A i)
  · rw [card_image_of_injective _ (blockRank_injective A)]
    simp

/-- The block ranks enumerate `0, …, n - 1` once each. -/
theorem sum_comp_blockRank {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i, f (blockRank A i) = ∑ k ∈ range n, f k := by
  rw [← image_blockRank A, sum_image fun i _ j _ h => blockRank_injective A h]

theorem blockRank_add_card_prec (i : Fin n) :
    blockRank A i + #{j | BlockPrec A j i} = n - 1 := by
  rw [blockRank, ← card_union_of_disjoint]
  · have : (({j | BlockPrec A i j} : Finset (Fin n)) ∪ ({j | BlockPrec A j i} : Finset (Fin n))) =
        univ.erase i := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
      constructor
      · rintro (h | h) rfl
        · exact blockPrec_irrefl A _ h
        · exact blockPrec_irrefl A _ h
      · intro h
        exact blockPrec_total A (Ne.symm h)
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · rw [disjoint_filter]
    intro j _ h h'
    exact blockPrec_asymm A h h'

/-- Counting the pairs in `S` ordered by `≺`: each two-element subset contributes once. -/
theorem two_mul_card_pairs (S : Finset (Fin n)) :
    2 * #((S ×ˢ S).filter fun x => BlockPrec A x.1 x.2) = #S * #S - #S := by
  rw [← offDiag_card, two_mul]
  have hswap : #((S ×ˢ S).filter fun x => BlockPrec A x.1 x.2) =
      #((S ×ˢ S).filter fun x => BlockPrec A x.2 x.1) := by
    refine card_bij (fun x _ => x.swap) (fun x hx => ?_) (fun x _ y _ h => ?_) (fun y hy => ?_)
    · simp only [mem_filter, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · exact Prod.swap_injective h
    · refine ⟨y.swap, ?_, Prod.swap_swap y⟩
      simp only [mem_filter, mem_product] at hy ⊢
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  conv_lhs => arg 2; rw [hswap]
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.1, h1.2, fun h => blockPrec_irrefl A x.1 (h ▸ h2)⟩
      · exact ⟨h1.1, h1.2, fun h => blockPrec_irrefl A x.1 (h ▸ h2)⟩
    · rintro ⟨h1, h2, h3⟩
      rcases blockPrec_total A h3 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
  · rw [disjoint_filter]
    intro x _ h h'
    exact blockPrec_asymm A h h'

/-- Pairs across `S` and its complement are ordered one way or the other. -/
theorem card_cross_add (S : Finset (Fin n)) :
    #((S ×ˢ Sᶜ).filter fun x => BlockPrec A x.1 x.2) +
      #((S ×ˢ Sᶜ).filter fun x => BlockPrec A x.2 x.1) = #S * #Sᶜ := by
  rw [← card_union_of_disjoint, ← card_product]
  · congr 1
    ext x
    simp only [mem_union, mem_filter, mem_product, mem_compl]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      have hne : x.1 ≠ x.2 := fun h => h2 (h ▸ h1)
      rcases blockPrec_total A hne with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
  · rw [disjoint_filter]
    intro x _ h h'
    exact blockPrec_asymm A h h'

theorem sum_card_filter_eq_card_product {T : Finset (Fin n)} (S : Finset (Fin n))
    (P : Fin n → Fin n → Prop) [DecidableRel P] :
    ∑ i ∈ S, #(T.filter fun j => P i j) = #((S ×ˢ T).filter fun x => P x.1 x.2) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun i _ => by rw [card_filter]

/-- The ranks over `S` split into pairs inside `S` and pairs leaving `S`. -/
theorem sum_blockRank (S : Finset (Fin n)) :
    ∑ i ∈ S, blockRank A i = #((S ×ˢ S).filter fun x => BlockPrec A x.1 x.2) +
      #((S ×ˢ Sᶜ).filter fun x => BlockPrec A x.1 x.2) := by
  rw [← sum_card_filter_eq_card_product S (BlockPrec A),
    ← sum_card_filter_eq_card_product S (BlockPrec A), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [blockRank, ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right)]
  congr 1
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

end BlockPrec

/-! ## Tuples of pairs -/

/-- The weight of a tuple of index pairs: `e_a - e_b` summed over the entries `(a, b)`. -/
def tupleWeight {n r : ℕ} (y : Fin r → Fin n × Fin n) (i : Fin n) : ℤ :=
  (#{l | (y l).1 = i} : ℤ) - #{l | (y l).2 = i}

theorem sum_tupleWeight {n r : ℕ} (y : Fin r → Fin n × Fin n) (S : Finset (Fin n)) :
    ∑ i ∈ S, tupleWeight y i = (#{l | (y l).1 ∈ S} : ℤ) - #{l | (y l).2 ∈ S} := by
  simp only [tupleWeight, sum_sub_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter]

theorem sum_univ_tupleWeight {n r : ℕ} (y : Fin r → Fin n × Fin n) :
    ∑ i, tupleWeight y i = 0 := by
  rw [sum_tupleWeight]
  simp

/-- **Tournament majorization.** For an injective tuple of pairs `(a, b)` with `a ∈ A`,
`b ∉ A`, the vector `ρ^A - ⟨y⟩` is majorized by `ρ = (n - 1, …, 0)`: it is the score vector of
the block-order tournament with the edges of `y` reversed. -/
theorem isMajorizedBy_blockRank_sub_tupleWeight {n r : ℕ} (A : Finset (Fin n))
    (y : Fin r → Fin n × Fin n) (hy : Function.Injective y)
    (hP : ∀ l, (y l).1 ∈ A ∧ (y l).2 ∉ A) :
    IsMajorizedBy (fun i => (blockRank univ i : ℤ))
      (fun i => (blockRank A i : ℤ) - tupleWeight y i) := by
  constructor
  · intro S
    set T := univ.filter (fun j : Fin n => (j : ℕ) < #S)
    have hSn : #S ≤ n := card_le_univ S |>.trans (by simp)
    have hT : #T = #S := by
      rw [Fin.card_filter_val_lt, min_eq_right hSn]
    have hTc : #Tᶜ = n - #S := by rw [card_compl, Fintype.card_fin, hT]
    have hSc : #Sᶜ = n - #S := by rw [card_compl, Fintype.card_fin]
    have hR : ∑ j ∈ T, blockRank univ j =
        #((T ×ˢ T).filter fun x => BlockPrec univ x.1 x.2) + #T * #Tᶜ := by
      rw [sum_blockRank]
      congr 1
      rw [filter_true_of_mem, card_product]
      intro x hx
      simp only [mem_product, mem_compl, T, mem_filter, mem_univ, true_and, not_lt] at hx
      rw [blockPrec_univ, Fin.lt_def]
      omega
    have hcount : (#{l | (y l).2 ∈ S} : ℤ) - #{l | (y l).1 ∈ S} ≤
        #((S ×ˢ Sᶜ).filter fun x => BlockPrec A x.2 x.1) := by
      have h1 : #{l | (y l).2 ∈ S} = #{l | (y l).2 ∈ S ∧ (y l).1 ∈ S} +
          #{l | (y l).2 ∈ S ∧ (y l).1 ∉ S} := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun l _ h h' => h'.2 h.2)]
        congr 1; ext l; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      have h2 : #{l | (y l).2 ∈ S ∧ (y l).1 ∈ S} ≤ #{l | (y l).1 ∈ S} :=
        card_le_card fun l => by simp only [mem_filter, mem_univ, true_and]; exact And.right
      have h3 : #{l | (y l).2 ∈ S ∧ (y l).1 ∉ S} ≤
          #((S ×ˢ Sᶜ).filter fun x => BlockPrec A x.2 x.1) := by
        refine card_le_card_of_injOn (fun l => ((y l).2, (y l).1)) (fun l hl => ?_) ?_
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hl
          simp only [coe_filter, mem_product, mem_compl, Set.mem_ofPred_eq]
          exact ⟨⟨hl.1, hl.2⟩, blockPrec_of_mem_of_not_mem A (hP l).1 (hP l).2⟩
        · intro l _ l' _ h
          simp only [Prod.mk.injEq] at h
          exact hy (Prod.ext h.2 h.1)
      push_cast [h1]
      omega
    have hL : ∑ i ∈ S, ((blockRank A i : ℤ) - tupleWeight y i) =
        ((∑ i ∈ S, blockRank A i : ℕ) : ℤ) -
          ((#{l | (y l).1 ∈ S} : ℤ) - #{l | (y l).2 ∈ S}) := by
      rw [sum_sub_distrib, sum_tupleWeight, Nat.cast_sum]
    have hRS : ∑ j ∈ T, (blockRank univ j : ℤ) = ((∑ j ∈ T, blockRank univ j : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [hL, hRS, hR, sum_blockRank A S]
    have hpS := two_mul_card_pairs A S
    have hpT := two_mul_card_pairs univ T
    have hcS := card_cross_add A S
    rw [hT] at hpT
    rw [hSc] at hcS
    rw [hT, hTc]
    have hsq : #S ≤ #S * #S := Nat.le_mul_self _
    zify [hsq, hSn] at hpS hpT hcS hcount ⊢
    linarith
  · simp only [sum_sub_distrib, sum_univ_tupleWeight, sub_zero]
    have h1 := sum_comp_blockRank A (fun k : ℕ => k)
    have h2 := sum_comp_blockRank (univ : Finset (Fin n)) (fun k : ℕ => k)
    rw [← Nat.cast_sum, ← Nat.cast_sum, h1, h2]

/-- `∑ (μ + ρ^A)² = ∑ μ² + ∑_{i ≺ j} (μ_i - μ_j) + (n - 1) ∑ μ + ∑_{k < n} k²`. -/
theorem sum_sq_add_blockRank {n : ℕ} (A : Finset (Fin n)) (μ : Fin n → ℤ) :
    ∑ i, (μ i + blockRank A i) ^ 2 =
      ∑ i, μ i ^ 2 + ∑ i, ∑ j, (if BlockPrec A i j then μ i - μ j else 0) +
        ((n : ℤ) - 1) * ∑ i, μ i + ∑ k ∈ range n, (k : ℤ) ^ 2 := by
  have hρ2 : ∑ i, ((blockRank A i : ℕ) : ℤ) ^ 2 = ∑ k ∈ range n, (k : ℤ) ^ 2 :=
    sum_comp_blockRank A (fun k => (k : ℤ) ^ 2)
  have hpair : ∑ i, ∑ j, (if BlockPrec A i j then μ i - μ j else 0) =
      ∑ i, μ i * blockRank A i - ∑ j, μ j * #{i | BlockPrec A i j} := by
    have : ∀ i j, (if BlockPrec A i j then μ i - μ j else 0) =
        (if BlockPrec A i j then μ i else 0) - (if BlockPrec A i j then μ j else 0) := by
      intro i j; split_ifs <;> simp
    simp only [this, sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, blockRank]
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hcomp : ∀ j, (#{i | BlockPrec A i j} : ℤ) = (n : ℤ) - 1 - blockRank A j := by
    intro j
    have h := congrArg (Nat.cast : ℕ → ℤ) (blockRank_add_card_prec A j)
    have hn : 1 ≤ n := Nat.zero_lt_of_lt j.2
    push_cast [Nat.cast_sub hn] at h
    linarith
  simp only [hcomp] at hpair
  have hexp : ∑ i, (μ i + blockRank A i) ^ 2 =
      ∑ i, μ i ^ 2 + 2 * ∑ i, μ i * blockRank A i + ∑ i, ((blockRank A i : ℕ) : ℤ) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hexp, hρ2, hpair]
  have : ∑ j, μ j * ((n : ℤ) - 1 - blockRank A j) =
      ((n : ℤ) - 1) * ∑ i, μ i - ∑ i, μ i * blockRank A i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- **The `p q` identity**: `∑_{a ∈ A} ρ^A_a + ∑_{b ∉ A} ρ^{Aᶜ}_b = ∑_{k < n} k + |A| |Aᶜ|`. -/
theorem sum_blockRank_add_sum_blockRank_compl {n : ℕ} (A : Finset (Fin n)) :
    ((∑ a ∈ A, blockRank A a + ∑ b ∈ Aᶜ, blockRank Aᶜ b : ℕ) : ℤ) =
      ∑ k ∈ range n, (k : ℤ) + #A * #Aᶜ := by
  have hcross : ∀ (B : Finset (Fin n)),
      #((B ×ˢ Bᶜ).filter fun x => BlockPrec B x.1 x.2) = #B * #Bᶜ := by
    intro B
    rw [filter_true_of_mem, card_product]
    intro x hx
    simp only [mem_product, mem_compl] at hx
    exact blockPrec_of_mem_of_not_mem B hx.1 hx.2
  have hA := sum_blockRank A A
  have hAc := sum_blockRank Aᶜ Aᶜ
  rw [hcross] at hA
  rw [hcross, compl_compl] at hAc
  have hpA := two_mul_card_pairs A A
  have hpAc := two_mul_card_pairs Aᶜ Aᶜ
  have hn : #A + #Aᶜ = n := by rw [card_add_card_compl, Fintype.card_fin]
  have hrange : (∑ k ∈ range n, (k : ℤ)) * 2 = n * (n - 1) := by
    have := sum_range_id_mul_two n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast [Nat.cast_sub hn] at h
      exact h
  have hsq1 : #A ≤ #A * #A := Nat.le_mul_self _
  have hsq2 : #Aᶜ ≤ #Aᶜ * #Aᶜ := Nat.le_mul_self _
  rw [Nat.cast_add, hA, hAc]
  zify [hsq1, hsq2] at hpA hpAc hn
  rw [← hn] at hrange
  push_cast
  nlinarith

end Langlands.Archimedean
