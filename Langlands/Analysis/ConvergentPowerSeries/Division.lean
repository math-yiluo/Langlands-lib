import Langlands.Analysis.ConvergentPowerSeries.Basic

/-!
# Weierstrass division for convergent power series

Fix distinct variables `t 0, …, t (k-1)` and exponents `a 0, …, a (k-1)`, and let `W` be a set of
further variables. Let `g j = X (t j) ^ a j * u j + h j` where `u j` has nonzero constant term and
every monomial of `h j` involves a variable of `W`. Then every convergent power series `F` can be
written as `F = ∑ j, Q j * g j + R` with `Q j`, `R` convergent and `R` *reduced*: every monomial of
`R` has `X (t j)`-degree `< a j` for every `j`.

The proof is the classical iteration. Split the monomials of `K` lexicographically: those with
`X (t 0)`-degree `≥ a 0`, then among the others those with `X (t 1)`-degree `≥ a 1`, and so on,
leaving a reduced remainder. Replacing `X (t j) ^ a j` by `u j⁻¹ * (g j - h j)` in the `j`-th
part writes `K` as a combination of the `g j`, a reduced part and an error term `E K`. The error
term has higher degree in the variables of `W`, and its weighted norm is at most half that of `K`
once the radii of the `W`-variables are small enough. Iterating, the partial quotients and
remainders converge coefficientwise, and the norm bounds show that the limits are convergent.
-/

open scoped ENNReal NNReal
open MvPowerSeries Finset

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*}

/-! ### Degree in a set of variables -/

/-- The total degree of the exponent `α` in the variables of `W`. -/
def partialDegree (W : Finset σ) (α : σ →₀ ℕ) : ℕ := ∑ i ∈ W, α i

theorem partialDegree_add (W : Finset σ) (α β : σ →₀ ℕ) :
    partialDegree W (α + β) = partialDegree W α + partialDegree W β := by
  simp [partialDegree, Finset.sum_add_distrib]

theorem partialDegree_single_of_notMem {W : Finset σ} {i : σ} (hi : i ∉ W) (n : ℕ) :
    partialDegree W (Finsupp.single i n) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact absurd (h ▸ hj) hi
  · rfl

theorem partialDegree_eq_zero_iff {W : Finset σ} {α : σ →₀ ℕ} :
    partialDegree W α = 0 ↔ ∀ i ∈ W, α i = 0 :=
  Finset.sum_eq_zero_iff

/-- `K` has no monomial of degree `< N` in the variables of `W`. -/
def VanishesBelow (W : Finset σ) (N : ℕ) (K : MvPowerSeries σ ℂ) : Prop :=
  ∀ α, partialDegree W α < N → coeff α K = 0

namespace VanishesBelow

variable {W : Finset σ} {N M : ℕ} {K L : MvPowerSeries σ ℂ}

theorem zero_left (W : Finset σ) (K : MvPowerSeries σ ℂ) : VanishesBelow W 0 K :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem zero (W : Finset σ) (N : ℕ) : VanishesBelow W N (0 : MvPowerSeries σ ℂ) :=
  fun _ _ => map_zero _

theorem mono (h : VanishesBelow W N K) (hMN : M ≤ N) : VanishesBelow W M K :=
  fun α hα => h α (lt_of_lt_of_le hα hMN)

theorem add (hK : VanishesBelow W N K) (hL : VanishesBelow W N L) : VanishesBelow W N (K + L) :=
  fun α hα => by rw [map_add, hK α hα, hL α hα, add_zero]

theorem neg (hK : VanishesBelow W N K) : VanishesBelow W N (-K) :=
  fun α hα => by rw [map_neg, hK α hα, neg_zero]

theorem sub (hK : VanishesBelow W N K) (hL : VanishesBelow W N L) : VanishesBelow W N (K - L) :=
  fun α hα => by rw [map_sub, hK α hα, hL α hα, sub_zero]

theorem sum {ι : Type*} (s : Finset ι) {K : ι → MvPowerSeries σ ℂ}
    (h : ∀ i ∈ s, VanishesBelow W N (K i)) : VanishesBelow W N (∑ i ∈ s, K i) :=
  fun α hα => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => h i hi α hα

theorem mul [DecidableEq σ] (hK : VanishesBelow W N K) (hL : VanishesBelow W M L) :
    VanishesBelow W (N + M) (K * L) := by
  intro α hα
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hlt : partialDegree W x.1 + partialDegree W x.2 < N + M := by
    rw [← partialDegree_add, hx]
    exact hα
  rcases lt_or_ge (partialDegree W x.1) N with h | h
  · rw [hK _ h, zero_mul]
  · rw [hL _ (by omega), mul_zero]

theorem eq_zero (h : ∀ N, VanishesBelow W N K) : K = 0 := by
  ext α
  exact h _ α (Nat.lt_succ_self _)

end VanishesBelow

/-! ### Coefficientwise limits -/

/-- The coefficientwise limit of a sequence of power series that stabilises in degree in the
variables of `W`: its coefficient at `α` is that of the term of index `partialDegree W α + 1`. -/
noncomputable def stableLimit (W : Finset σ) (S : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun α => coeff α (S (partialDegree W α + 1))

theorem coeff_stableLimit (W : Finset σ) (S : ℕ → MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    coeff α (stableLimit W S) = coeff α (S (partialDegree W α + 1)) :=
  rfl

theorem coeff_stableLimit_of_lt {W : Finset σ} {S : ℕ → MvPowerSeries σ ℂ}
    (hS : ∀ N M, N ≤ M → VanishesBelow W N (S M - S N)) {N : ℕ} {α : σ →₀ ℕ}
    (hα : partialDegree W α < N) : coeff α (stableLimit W S) = coeff α (S N) := by
  rw [coeff_stableLimit]
  have := hS _ _ (Nat.succ_le_of_lt hα) α (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

theorem vanishesBelow_sub_stableLimit {W : Finset σ} {S : ℕ → MvPowerSeries σ ℂ}
    (hS : ∀ N M, N ≤ M → VanishesBelow W N (S M - S N)) (N : ℕ) :
    VanishesBelow W N (S N - stableLimit W S) :=
  fun α hα => by rw [map_sub, coeff_stableLimit_of_lt hS hα, sub_self]

theorem vanishesBelow_sum_range_sub {W : Finset σ} {Y : ℕ → MvPowerSeries σ ℂ}
    (hY : ∀ n, VanishesBelow W n (Y n)) (N M : ℕ) (hNM : N ≤ M) :
    VanishesBelow W N (∑ n ∈ range M, Y n - ∑ n ∈ range N, Y n) := by
  rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  exact VanishesBelow.sum _ fun n hn => (hY n).mono (Finset.mem_Ico.mp hn).1

/-! ### Multiplication by a power of a variable -/

theorem coeff_X_pow_mul' (i : σ) (n : ℕ) (K : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    coeff β (X i ^ n * K) =
      if n ≤ β i then coeff (β - Finsupp.single i n) K else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]
  by_cases h : n ≤ β i
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Finsupp.single_le_iff.mp h')), ite_eq_right h]

/-- The quotient by `X i ^ n` of the part of `K` of `X i`-degree at least `n`. -/
noncomputable def shiftCoeff (i : σ) (n : ℕ) (K : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun α => coeff (α + Finsupp.single i n) K

theorem coeff_shiftCoeff (i : σ) (n : ℕ) (K : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    coeff α (shiftCoeff i n K) = coeff (α + Finsupp.single i n) K :=
  rfl

section Norms

variable [Fintype σ] [DecidableEq σ]

/-- If the coefficients of `K'` are bounded by those of `K` shifted by `X i ^ n`, then
`pnorm r K' * r i ^ n ≤ pnorm r K`. (The bound is stated as a product, so it holds also when
`r i = 0`.) -/
theorem pnorm_mul_pow_le_of_nnnorm_coeff_le {r : σ → ℝ≥0} {K K' : MvPowerSeries σ ℂ} (i : σ)
    (n : ℕ) (h : ∀ α, ‖coeff α K'‖₊ ≤ ‖coeff (α + Finsupp.single i n) K‖₊) :
    pnorm r K' * ((r i ^ n : ℝ≥0) : ℝ≥0∞) ≤ pnorm r K := by
  unfold pnorm
  rw [← ENNReal.tsum_mul_right]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun α : σ →₀ ℕ => α + Finsupp.single i n) (add_left_injective _)
    (fun d => ((‖coeff d K‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞)))
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, monoWeight_add, monoWeight_single, mul_assoc]
  exact mul_le_mul_of_nonneg_right (h α) zero_le

theorem pnorm_shiftCoeff_mul_le (r : σ → ℝ≥0) (i : σ) (n : ℕ) (K : MvPowerSeries σ ℂ) :
    pnorm r (shiftCoeff i n K) * ((r i ^ n : ℝ≥0) : ℝ≥0∞) ≤ pnorm r K :=
  pnorm_mul_pow_le_of_nnnorm_coeff_le i n fun _ => le_of_eq rfl

end Norms

theorem X_pow_mul_shiftCoeff_add (i : σ) (n : ℕ) (K : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    coeff β (X i ^ n * shiftCoeff i n K) = if n ≤ β i then coeff β K else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : n ≤ β i
  · rw [ite_eq_left h, ite_eq_left h, coeff_shiftCoeff,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ### The lexicographic splitting -/

section Split

variable {k : ℕ} (t : Fin k → σ) (a : Fin k → ℕ)

/-- An exponent is *reduced* if its degree in `X (t j)` is `< a j` for every `j`. -/
def IsReduced (β : σ →₀ ℕ) : Prop := ∀ j, β (t j) < a j

/-- The exponent `β` belongs to the `j`-th part of the splitting: its `X (t j)`-degree is at
least `a j` and its `X (t i)`-degree is `< a i` for `i < j`. -/
def SplitCond (j : Fin k) (β : σ →₀ ℕ) : Prop := a j ≤ β (t j) ∧ ∀ i < j, β (t i) < a i

open Classical in
/-- The `j`-th part of the splitting of `K`, divided by `X (t j) ^ a j`. -/
noncomputable def splitPart (j : Fin k) (K : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun α => if ∀ i < j, α (t i) < a i then coeff (α + Finsupp.single (t j) (a j)) K else 0

open Classical in
/-- The reduced part of `K`. -/
noncomputable def reducedPart (K : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun α => if IsReduced t a α then coeff α K else 0

variable {t a}

theorem coeff_reducedPart_of_not {K : MvPowerSeries σ ℂ} {β : σ →₀ ℕ}
    (hβ : ¬IsReduced t a β) : coeff β (reducedPart t a K) = 0 := by
  classical
  change (if IsReduced t a β then coeff β K else 0) = 0
  exact ite_eq_right hβ

open Classical in
theorem coeff_X_pow_mul_splitPart (ht : Function.Injective t) (j : Fin k)
    (K : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    coeff β (X (t j) ^ a j * splitPart t a j K) =
      if SplitCond t a j β then coeff β K else 0 := by
  classical
  rw [coeff_X_pow_mul']
  have hsub : ∀ i, i ≠ j → (β - Finsupp.single (t j) (a j)) (t i) = β (t i) := by
    intro i hij
    rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (fun h => hij (ht h).symm), tsub_zero]
  by_cases h : a j ≤ β (t j)
  · rw [ite_eq_left h]
    change (if ∀ i < j, (β - Finsupp.single (t j) (a j)) (t i) < a i then
      coeff (β - Finsupp.single (t j) (a j) + Finsupp.single (t j) (a j)) K else 0) = _
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]
    by_cases hc : ∀ i < j, β (t i) < a i
    · have hc' : ∀ i < j, (β - Finsupp.single (t j) (a j)) (t i) < a i := fun i hi => by
        rw [hsub i hi.ne]
        exact hc i hi
      rw [ite_eq_left hc', ite_eq_left (show SplitCond t a j β from ⟨h, hc⟩)]
    · have hc' : ¬∀ i < j, (β - Finsupp.single (t j) (a j)) (t i) < a i := fun h' =>
        hc fun i hi => by simpa [hsub i hi.ne] using h' i hi
      rw [ite_eq_right hc', ite_eq_right (show ¬SplitCond t a j β from fun h' => hc h'.2)]
  · rw [ite_eq_right h, ite_eq_right (show ¬SplitCond t a j β from fun h' => h h'.1)]

/-- The splitting decomposes `K`. -/
theorem sum_X_pow_mul_splitPart_add_reducedPart (ht : Function.Injective t)
    (K : MvPowerSeries σ ℂ) :
    ∑ j, X (t j) ^ a j * splitPart t a j K + reducedPart t a K = K := by
  classical
  ext β
  rw [map_add, map_sum]
  simp_rw [coeff_X_pow_mul_splitPart ht]
  by_cases hβ : IsReduced t a β
  · have hne : ∀ j, ¬SplitCond t a j β := fun j h => absurd (hβ j) (not_lt.mpr h.1)
    simp only [hne, ite_false, Finset.sum_const_zero, zero_add]
    change (if IsReduced t a β then coeff β K else 0) = _
    exact ite_eq_left hβ
  · rw [coeff_reducedPart_of_not hβ, add_zero]
    have hs : (univ.filter fun j => a j ≤ β (t j)).Nonempty := by
      simp only [IsReduced, not_forall, not_lt] at hβ
      obtain ⟨j, hj⟩ := hβ
      exact ⟨j, by simpa using hj⟩
    set j₀ := (univ.filter fun j => a j ≤ β (t j)).min' hs
    have hj₀ : a j₀ ≤ β (t j₀) := by
      simpa using Finset.min'_mem _ hs
    have hmin : ∀ j, a j ≤ β (t j) → j₀ ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simpa using hj)
    have hcond : SplitCond t a j₀ β :=
      ⟨hj₀, fun i hi => lt_of_not_ge fun h => absurd (hmin i h) (not_le.mpr hi)⟩
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left hcond
    · intro j _ hj
      refine ite_eq_right fun h => ?_
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact absurd (hmin j h.1) (not_le.mpr hlt)
      · exact absurd hj₀ (not_le.mpr (h.2 j₀ hgt))
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem pnorm_splitPart_mul_le [Fintype σ] [DecidableEq σ] (r : σ → ℝ≥0) (j : Fin k) (K : MvPowerSeries σ ℂ) :
    pnorm r (splitPart t a j K) * ((r (t j) ^ a j : ℝ≥0) : ℝ≥0∞) ≤ pnorm r K := by
  classical
  refine pnorm_mul_pow_le_of_nnnorm_coeff_le (t j) (a j) fun α => ?_
  change ‖(if ∀ i < j, α (t i) < a i then coeff (α + Finsupp.single (t j) (a j)) K else 0)‖₊
    ≤ _
  split_ifs
  · exact le_rfl
  · simp

theorem pnorm_reducedPart_le [Fintype σ] (r : σ → ℝ≥0) (K : MvPowerSeries σ ℂ) :
    pnorm r (reducedPart t a K) ≤ pnorm r K := by
  classical
  unfold pnorm
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [ENNReal.coe_le_coe]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  change ‖(if IsReduced t a α then coeff α K else 0)‖₊ ≤ _
  split_ifs
  · exact le_rfl
  · simp

theorem VanishesBelow.splitPart {W : Finset σ} (htW : ∀ j, t j ∉ W) {N : ℕ}
    {K : MvPowerSeries σ ℂ} (hK : VanishesBelow W N K) (j : Fin k) :
    VanishesBelow W N (splitPart t a j K) := by
  classical
  intro α hα
  change (if ∀ i < j, α (t i) < a i then coeff (α + Finsupp.single (t j) (a j)) K else 0) = 0
  split_ifs
  · refine hK _ ?_
    rw [partialDegree_add, partialDegree_single_of_notMem (htW j), add_zero]
    exact hα
  · rfl

theorem VanishesBelow.reducedPart {W : Finset σ} {N : ℕ} {K : MvPowerSeries σ ℂ}
    (hK : VanishesBelow W N K) : VanishesBelow W N (reducedPart t a K) := by
  classical
  intro α hα
  change (if IsReduced t a α then coeff α K else 0) = 0
  split_ifs
  · exact hK α hα
  · rfl

end Split

/-! ### Auxiliary estimates -/

theorem sum_range_inv_two_pow_le (N : ℕ) : ∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n ≤ 2 := by
  calc ∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n ≤ ∑' n, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.sum_le_tsum _
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem natCast_mul_inv_le_one (k : ℕ) : (k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (ENNReal.mul_inv_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k)).le

/-- Finitely many positive radii have a common positive lower bound. -/
theorem exists_radius_le_family {ι : Type*} [Finite ι] (ρ : ι → σ → ℝ≥0)
    (hρ : ∀ j i, 0 < ρ j i) : ∃ r : σ → ℝ≥0, (∀ i, 0 < r i) ∧ ∀ j, r ≤ ρ j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun _ => one_pos, fun j => isEmptyElim j⟩
  · refine ⟨fun i => ρ (Finite.exists_min fun j => ρ j i).choose i, fun i => hρ _ _,
      fun j i => (Finite.exists_min fun j => ρ j i).choose_spec j⟩

/-- A property of small positive numbers holding for each of finitely many indices holds for
all of them at once. -/
theorem exists_pos_forall_of_antitone {ι : Type*} [Finite ι] (P : ι → ℝ≥0 → Prop)
    (hP : ∀ j s s', s ≤ s' → P j s' → P j s) (hex : ∀ j, ∃ s, 0 < s ∧ P j s) :
    ∃ s : ℝ≥0, 0 < s ∧ ∀ j, P j s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
  · choose s hs0 hs using hex
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min s
    exact ⟨s j₀, hs0 j₀, fun j => hP j _ _ (hj₀ j) (hs j)⟩

/-! ### The division theorem -/

/-- **Weierstrass division** by several convergent series `X (t j) ^ a j * u j + h j`, where
`u j` has nonzero constant coefficient and every monomial of `h j` involves a variable of `W`. -/
theorem exists_eq_sum_mul_add [Fintype σ] [DecidableEq σ] {k : ℕ} {t : Fin k → σ} (ht : Function.Injective t)
    {a : Fin k → ℕ} {W : Finset σ} (htW : ∀ j, t j ∉ W) {u h : Fin k → MvPowerSeries σ ℂ}
    (hu : ∀ j, IsConvergent (u j)) (hu0 : ∀ j, constantCoeff (u j) ≠ 0)
    (hh : ∀ j, IsConvergent (h j)) (hhW : ∀ j, VanishesBelow W 1 (h j))
    {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    ∃ (Q : Fin k → MvPowerSeries σ ℂ) (R : MvPowerSeries σ ℂ),
      (∀ j, IsConvergent (Q j)) ∧ IsConvergent R ∧
      F = ∑ j, Q j * (X (t j) ^ a j * u j + h j) + R ∧
      ∀ β, coeff β R ≠ 0 → IsReduced t a β := by
  classical
  set g : Fin k → MvPowerSeries σ ℂ := fun j => X (t j) ^ a j * u j + h j with hg_def
  set v : Fin k → MvPowerSeries σ ℂ := fun j => (u j)⁻¹ with hv_def
  have huv : ∀ j, u j * v j = 1 := fun j => MvPowerSeries.mul_inv_cancel _ (hu0 j)
  have hv : ∀ j, IsConvergent (v j) := fun j => (hu j).inv
  set B : Fin k → MvPowerSeries σ ℂ := fun j => v j * h j with hB_def
  have hBW : ∀ j, VanishesBelow W 1 (B j) := fun j => by
    simpa using (VanishesBelow.zero_left W (v j)).mul (hhW j)
  -- the error operator
  set E : MvPowerSeries σ ℂ → MvPowerSeries σ ℂ :=
    fun K => -∑ j, splitPart t a j K * B j with hE_def
  have hE_raise : ∀ N K, VanishesBelow W N K → VanishesBelow W (N + 1) (E K) := by
    intro N K hK
    exact (VanishesBelow.sum _ fun j _ => (hK.splitPart htW j).mul (hBW j)).neg
  have hE_id : ∀ K, K = ∑ j, splitPart t a j K * v j * g j + E K + reducedPart t a K := by
    intro K
    have hj : ∀ j, splitPart t a j K * v j * g j =
        X (t j) ^ a j * splitPart t a j K + splitPart t a j K * B j := by
      intro j
      calc splitPart t a j K * v j * g j
          = X (t j) ^ a j * splitPart t a j K * (u j * v j) + splitPart t a j K * (v j * h j) := by
            rw [hg_def]
            ring
        _ = _ := by rw [huv, mul_one]
    simp_rw [hj, Finset.sum_add_distrib, hE_def]
    rw [add_neg_cancel_right]
    exact (sum_X_pow_mul_splitPart_add_reducedPart ht K).symm
  -- the iteration
  set G : ℕ → MvPowerSeries σ ℂ := fun n => E^[n] F with hG_def
  have hG_succ : ∀ n, G (n + 1) = E (G n) := fun n => Function.iterate_succ_apply' E n F
  have hG_van : ∀ n, VanishesBelow W n (G n) := by
    intro n
    induction n with
    | zero => exact VanishesBelow.zero_left W _
    | succ n ih => rw [hG_succ]; exact hE_raise n _ ih
  set Qs : Fin k → ℕ → MvPowerSeries σ ℂ :=
    fun j N => ∑ n ∈ range N, splitPart t a j (G n) * v j with hQs_def
  set Rs : ℕ → MvPowerSeries σ ℂ := fun N => ∑ n ∈ range N, reducedPart t a (G n) with hRs_def
  have hId : ∀ N, F = ∑ j, Qs j N * g j + G N + Rs N := by
    intro N
    induction N with
    | zero => simp [hQs_def, hRs_def, hG_def]
    | succ N ih =>
      have h1 := hE_id (G N)
      rw [← hG_succ] at h1
      have h2 : ∀ j, Qs j (N + 1) * g j = Qs j N * g j + splitPart t a j (G N) * v j * g j :=
        fun j => by rw [hQs_def]; simp only [Finset.sum_range_succ, add_mul]
      have h3 : Rs (N + 1) = Rs N + reducedPart t a (G N) := by
        rw [hRs_def]; simp only [Finset.sum_range_succ]
      rw [h3]
      simp_rw [h2, Finset.sum_add_distrib]
      calc F = ∑ j, Qs j N * g j + G N + Rs N := ih
        _ = ∑ j, Qs j N * g j + (∑ j, splitPart t a j (G N) * v j * g j + G (N + 1) +
              reducedPart t a (G N)) + Rs N := by rw [← h1]
        _ = _ := by ring
  have hQs_stab : ∀ j N M, N ≤ M → VanishesBelow W N (Qs j M - Qs j N) := fun j =>
    vanishesBelow_sum_range_sub (fun n => by
      simpa using ((hG_van n).splitPart htW j).mul (VanishesBelow.zero_left W (v j)))
  have hRs_stab : ∀ N M, N ≤ M → VanishesBelow W N (Rs M - Rs N) :=
    vanishesBelow_sum_range_sub fun n => (hG_van n).reducedPart
  set Q : Fin k → MvPowerSeries σ ℂ := fun j => stableLimit W (Qs j) with hQ_def
  set R : MvPowerSeries σ ℂ := stableLimit W Rs with hR_def
  -- the division identity
  have hdiv : F = ∑ j, Q j * g j + R := by
    have hzero : F - (∑ j, Q j * g j + R) = 0 := by
      refine VanishesBelow.eq_zero (W := W) fun N => ?_
      have : F - (∑ j, Q j * g j + R) =
          ∑ j, (Qs j N - Q j) * g j + G N + (Rs N - R) := by
        calc F - (∑ j, Q j * g j + R)
            = (∑ j, Qs j N * g j + G N + Rs N) - (∑ j, Q j * g j + R) := by rw [← hId N]
          _ = _ := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            ring
      rw [this]
      refine ((VanishesBelow.sum _ fun j _ => ?_).add (hG_van N)).add
        (vanishesBelow_sub_stableLimit hRs_stab N)
      simpa using (vanishesBelow_sub_stableLimit (hQs_stab j) N).mul
        (VanishesBelow.zero_left W (g j))
    exact sub_eq_zero.mp hzero
  -- reducedness of the remainder
  have hred : ∀ β, coeff β R ≠ 0 → IsReduced t a β := by
    intro β hβ
    by_contra hnot
    refine hβ ?_
    rw [hR_def, coeff_stableLimit, hRs_def, map_sum]
    exact Finset.sum_eq_zero fun n _ => coeff_reducedPart_of_not hnot
  -- norm estimates: a common polyradius
  choose rF hrF0 hrF using hF
  choose ru hru0 hru using hu
  choose rv hrv0 hrv using hv
  choose rh hrh0 hrh using hh
  obtain ⟨r₀, hr₀0, hr₀le⟩ := exists_radius_le_family
    (ι := Option (Fin k ⊕ Fin k ⊕ Fin k))
    (fun x => match x with
      | none => rF
      | some (Sum.inl j) => ru j
      | some (Sum.inr (Sum.inl j)) => rv j
      | some (Sum.inr (Sum.inr j)) => rh j)
    (fun x i => match x with
      | none => hrF0 i
      | some (Sum.inl j) => hru0 j i
      | some (Sum.inr (Sum.inl j)) => hrv0 j i
      | some (Sum.inr (Sum.inr j)) => hrh0 j i)
  have hF₀ : pnorm r₀ F ≠ ⊤ := ne_top_of_le_ne_top hrF (pnorm_mono (hr₀le none) F)
  have hv₀ : ∀ j, pnorm r₀ (v j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hrv j) (pnorm_mono (hr₀le (some (Sum.inr (Sum.inl j)))) _)
  have hh₀ : ∀ j, pnorm r₀ (h j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hrh j) (pnorm_mono (hr₀le (some (Sum.inr (Sum.inr j)))) _)
  have hB₀ : ∀ j, pnorm r₀ (B j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hv₀ j) (hh₀ j)) (pnorm_mul_le r₀ _ _)
  -- the weights `c j = r₀ (t j) ^ a j`
  set c : Fin k → ℝ≥0∞ := fun j => ((r₀ (t j) ^ a j : ℝ≥0) : ℝ≥0∞) with hc_def
  have hc0 : ∀ j, c j ≠ 0 := fun j => by
    simp only [hc_def, ne_eq, ENNReal.coe_eq_zero]
    exact pow_ne_zero _ (hr₀0 _).ne'
  have hctop : ∀ j, c j ≠ ⊤ := fun j => ENNReal.coe_ne_top
  -- shrink the radii of the `W`-variables
  set rsc : ℝ≥0 → σ → ℝ≥0 := fun s i => if i ∈ W then s * r₀ i else r₀ i with hrsc_def
  have hrsc_mono : ∀ s s', s ≤ s' → rsc s ≤ rsc s' := fun s s' hss' i => by
    simp only [hrsc_def]
    split_ifs
    · exact mul_le_mul_of_nonneg_right hss' zero_le
    · exact le_rfl
  have hPanti : ∀ (j : Fin k) (s s' : ℝ≥0), s ≤ s' →
      pnorm (rsc s') (B j) < c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹ →
      pnorm (rsc s) (B j) < c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹ := fun j s s' hss' h' =>
    lt_of_le_of_lt (pnorm_mono (hrsc_mono s s' hss') _) h'
  obtain ⟨s₁, hs₁0, hs₁⟩ := exists_pos_forall_of_antitone
    (fun j s => pnorm (rsc s) (B j) < c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹) hPanti
    (fun j => by
      obtain ⟨s, hs0, -, hs⟩ := exists_pnorm_lt_of_coeff_eq_zero W (hB₀ j)
        (fun d hd => hBW j d (by rw [partialDegree_eq_zero_iff.mpr hd]; exact Nat.one_pos))
        (ε := c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹)
        (mul_ne_zero (mul_ne_zero (hc0 j) (by simp)) (by simp))
      exact ⟨s, hs0, hs⟩)
  set s : ℝ≥0 := min s₁ 1 with hs_def
  have hs0 : 0 < s := lt_min hs₁0 one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hs : ∀ j, pnorm (rsc s) (B j) < c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹ := fun j =>
    hPanti j s s₁ (min_le_left _ _) (hs₁ j)
  set r : σ → ℝ≥0 := rsc s with hr_def
  have hr0 : ∀ i, 0 < r i := fun i => by
    simp only [hr_def, hrsc_def]
    split_ifs
    · exact mul_pos hs0 (hr₀0 i)
    · exact hr₀0 i
  have hrr₀ : r ≤ r₀ := fun i => by
    simp only [hr_def, hrsc_def]
    split_ifs
    · exact mul_le_of_le_one_left zero_le hs1
    · exact le_rfl
  have hrt : ∀ j, r (t j) = r₀ (t j) := fun j => by
    simp only [hr_def, hrsc_def, ite_eq_right (htW j)]
  have hFr : pnorm r F ≠ ⊤ := ne_top_of_le_ne_top hF₀ (pnorm_mono hrr₀ F)
  have hvr : ∀ j, pnorm r (v j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hv₀ j) (pnorm_mono hrr₀ _)
  -- the error operator halves the norm
  have hsplit : ∀ j K, pnorm r (splitPart t a j K) * c j ≤ pnorm r K := fun j K => by
    have := pnorm_splitPart_mul_le (t := t) (a := a) r j K
    rwa [hrt] at this
  have hE_norm : ∀ K, pnorm r (E K) ≤ 2⁻¹ * pnorm r K := by
    intro K
    calc pnorm r (E K) = pnorm r (∑ j, splitPart t a j K * B j) := by
          rw [hE_def, pnorm_neg]
      _ ≤ ∑ j, pnorm r (splitPart t a j K * B j) := pnorm_sum_le r _ _
      _ ≤ ∑ j, pnorm r (splitPart t a j K) * (c j * 2⁻¹ * (k : ℝ≥0∞)⁻¹) := by
          refine Finset.sum_le_sum fun j _ => (pnorm_mul_le r _ _).trans ?_
          gcongr
          exact (hs j).le
      _ = ∑ j, pnorm r (splitPart t a j K) * c j * (2⁻¹ * (k : ℝ≥0∞)⁻¹) := by
          simp only [mul_assoc]
      _ ≤ ∑ _j : Fin k, pnorm r K * (2⁻¹ * (k : ℝ≥0∞)⁻¹) := by
          gcongr with j
          exact hsplit j K
      _ = 2⁻¹ * pnorm r K * ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2⁻¹ * pnorm r K * 1 := by gcongr; exact natCast_mul_inv_le_one k
      _ = 2⁻¹ * pnorm r K := mul_one _
  have hG_norm : ∀ n, pnorm r (G n) ≤ (2⁻¹) ^ n * pnorm r F := by
    intro n
    induction n with
    | zero => simp [hG_def]
    | succ n ih =>
      rw [hG_succ, pow_succ, mul_comm ((2⁻¹ : ℝ≥0∞) ^ n), mul_assoc]
      exact (hE_norm _).trans (by gcongr)
  -- bounds for the partial quotients and remainders
  have hQs_norm : ∀ j N, pnorm r (Qs j N) ≤ 2 * (pnorm r F / c j * pnorm r (v j)) := by
    intro j N
    calc pnorm r (Qs j N) ≤ ∑ n ∈ range N, pnorm r (splitPart t a j (G n) * v j) :=
          pnorm_sum_le r _ _
      _ ≤ ∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n * (pnorm r F / c j * pnorm r (v j)) := by
          refine Finset.sum_le_sum fun n _ => (pnorm_mul_le r _ _).trans ?_
          rw [← mul_assoc]
          gcongr
          rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (hc0 j)) (Or.inl (hctop j))]
          exact (hsplit j _).trans (hG_norm n)
      _ = (∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n) * (pnorm r F / c j * pnorm r (v j)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (pnorm r F / c j * pnorm r (v j)) := by
          gcongr
          exact sum_range_inv_two_pow_le N
  have hRs_norm : ∀ N, pnorm r (Rs N) ≤ 2 * pnorm r F := by
    intro N
    calc pnorm r (Rs N) ≤ ∑ n ∈ range N, pnorm r (reducedPart t a (G n)) := pnorm_sum_le r _ _
      _ ≤ ∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n * pnorm r F :=
          Finset.sum_le_sum fun n _ => (pnorm_reducedPart_le r _).trans (hG_norm n)
      _ = (∑ n ∈ range N, (2⁻¹ : ℝ≥0∞) ^ n) * pnorm r F := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * pnorm r F := by
          gcongr
          exact sum_range_inv_two_pow_le N
  refine ⟨Q, R, fun j => ?_, ?_, hdiv, hred⟩
  · refine IsConvergent.of_le hr0 (C := 2 * (pnorm r F / c j * pnorm r (v j)))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.mul_ne_top (ENNReal.div_ne_top hFr (hc0 j)) (hvr j))) ?_
    exact pnorm_le_of_forall_coeff_eq (partialDegree W) (Qs j)
      (fun N d hd => coeff_stableLimit_of_lt (hQs_stab j) hd) (hQs_norm j)
  · refine IsConvergent.of_le hr0 (C := 2 * pnorm r F)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hFr) ?_
    exact pnorm_le_of_forall_coeff_eq (partialDegree W) Rs
      (fun N d hd => coeff_stableLimit_of_lt hRs_stab hd) hRs_norm

/-- **Weierstrass division** by convergent series `g j` that are regular of order `a j` in
`X (t j)` modulo the variables of `W`: the coefficient of `X (t j) ^ a j` in `g j` is nonzero,
and every monomial of `g j` not involving a variable of `W` has `X (t j)`-degree at least
`a j`. -/
theorem exists_eq_sum_mul_add_of_regular [Fintype σ] [DecidableEq σ] {k : ℕ} {t : Fin k → σ}
    (ht : Function.Injective t) {a : Fin k → ℕ} {W : Finset σ} (htW : ∀ j, t j ∉ W)
    {g : Fin k → MvPowerSeries σ ℂ} (hg : ∀ j, IsConvergent (g j))
    (hreg : ∀ j β, partialDegree W β = 0 → β (t j) < a j → coeff β (g j) = 0)
    (he : ∀ j, coeff (Finsupp.single (t j) (a j)) (g j) ≠ 0)
    {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    ∃ (Q : Fin k → MvPowerSeries σ ℂ) (R : MvPowerSeries σ ℂ),
      (∀ j, IsConvergent (Q j)) ∧ IsConvergent R ∧
      F = ∑ j, Q j * g j + R ∧ ∀ β, coeff β R ≠ 0 → IsReduced t a β := by
  set u : Fin k → MvPowerSeries σ ℂ := fun j => shiftCoeff (t j) (a j) (g j) with hu_def
  set h : Fin k → MvPowerSeries σ ℂ := fun j => g j - X (t j) ^ a j * u j with hh_def
  have hu : ∀ j, IsConvergent (u j) := by
    intro j
    obtain ⟨r, hr, hgr⟩ := hg j
    have hpos : ((r (t j) ^ a j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      simpa using (pow_pos (hr (t j)) (a j)).ne'
    exact IsConvergent.of_le hr (ENNReal.div_ne_top hgr hpos)
      ((ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.coe_ne_top)).mpr
        (pnorm_shiftCoeff_mul_le r (t j) (a j) (g j)))
  have hu0 : ∀ j, constantCoeff (u j) ≠ 0 := by
    intro j
    rw [← coeff_zero_eq_constantCoeff_apply, hu_def, coeff_shiftCoeff, zero_add]
    exact he j
  have hh : ∀ j, IsConvergent (h j) := by
    intro j
    have : h j ∈ convergentSubalgebra σ :=
      sub_mem (mem_convergentSubalgebra.mpr (hg j))
        (mul_mem (pow_mem (X_mem_convergentSubalgebra _) _) (mem_convergentSubalgebra.mpr (hu j)))
    exact mem_convergentSubalgebra.mp this
  have hhW : ∀ j, VanishesBelow W 1 (h j) := by
    intro j β hβ
    rw [hh_def, hu_def]
    simp only
    rw [map_sub, X_pow_mul_shiftCoeff_add]
    by_cases hb : a j ≤ β (t j)
    · rw [ite_eq_left hb, sub_self]
    · rw [ite_eq_right hb, sub_zero]
      exact hreg j β (Nat.lt_one_iff.mp hβ) (not_le.mp hb)
  obtain ⟨Q, R, hQ, hR, hdiv, hred⟩ :=
    exists_eq_sum_mul_add ht htW hu hu0 hh hhW hF
  refine ⟨Q, R, hQ, hR, ?_, hred⟩
  have hg' : ∀ j, X (t j) ^ a j * u j + h j = g j := fun j => by
    rw [hh_def]
    exact add_sub_cancel _ _
  simpa only [hg'] using hdiv

end Langlands.Analysis.ConvergentPowerSeries
