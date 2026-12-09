import Langlands.Global.AdelicGLBlockSiegel
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Logarithmic and height bounds for block Siegel representatives -/

noncomputable section

universe u

open NumberField Set
open Langlands.GeneralLinear
open scoped NNReal

namespace Langlands.Global.PrimitiveAdelicHeight

variable {r : ℕ}

private def adjacentBlockPairs (P : BlockShape r) :
    Finset (Σ i : Fin P.length, Fin (P.size i) × Fin (P.size i)) :=
  Finset.univ.filter fun p => p.2.1.val + 1 = p.2.2.val

/-- The largest adjacent log gap within the blocks, with zero included. -/
def blockAdjacentLogGap (P : BlockShape r) (x : Fin r → ℝ) : ℝ := by
  classical
  exact (insert 0 ((adjacentBlockPairs P).image fun p =>
    x (P.index p.1 p.2.1) - x (P.index p.1 p.2.2))).max' (Finset.insert_nonempty _ _)

theorem blockAdjacentLogGap_nonneg (P : BlockShape r) (x : Fin r → ℝ) :
    0 ≤ blockAdjacentLogGap P x := by
  classical
  unfold blockAdjacentLogGap
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem sub_le_blockAdjacentLogGap (P : BlockShape r) (x : Fin r → ℝ)
    (i : Fin P.length) (j k : Fin (P.size i)) (hjk : j.val + 1 = k.val) :
    x (P.index i j) - x (P.index i k) ≤ blockAdjacentLogGap P x := by
  classical
  unfold blockAdjacentLogGap
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨⟨i, j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩

theorem exists_adjacent_eq_blockAdjacentLogGap (P : BlockShape r) (x : Fin r → ℝ)
    (h : 0 < blockAdjacentLogGap P x) :
    ∃ (i : Fin P.length) (j k : Fin (P.size i)), j.val + 1 = k.val ∧
      x (P.index i j) - x (P.index i k) = blockAdjacentLogGap P x := by
  classical
  let S := (adjacentBlockPairs P).image fun p => x (P.index p.1 p.2.1) - x (P.index p.1 p.2.2)
  have hm : blockAdjacentLogGap P x ∈ insert 0 S :=
    Finset.max'_mem _ (Finset.insert_nonempty _ _)
  obtain ⟨⟨i, j, k⟩, hp, he⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left h.ne')
  exact ⟨i, j, k, (Finset.mem_filter.mp hp).2, he⟩

private theorem sub_le_mul_of_adjacent_le {n : ℕ} (y : Fin n → ℝ) (s : ℝ)
    (h : ∀ j k : Fin n, j.val + 1 = k.val → y k - y j ≤ s)
    (j k : Fin n) (hjk : j ≤ k) :
    y k - y j ≤ ((k.val - j.val : ℕ) : ℝ) * s := by
  generalize he : k.val - j.val = m
  induction m generalizing k with
  | zero =>
    have : k = j := Fin.ext (by omega)
    simp [this]
  | succ m ih =>
    let l : Fin n := ⟨k.val - 1, by omega⟩
    have hlk : l.val + 1 = k.val := by dsimp [l]; omega
    have hjl : j ≤ l := by change j.val ≤ k.val - 1; omega
    have hdiff : l.val - j.val = m := by dsimp [l]; omega
    have h₁ := ih l hjl hdiff
    have h₂ := h l k hlk
    push_cast
    linarith

private theorem block_size_le (P : BlockShape r) (i : Fin P.length) : P.size i ≤ r := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (P.index i) (P.index i).injective

private theorem block_log_sub_le (P : BlockShape r) {x : Fin r → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ blockSiegelChamber P t)
    (i : Fin P.length) (j k : Fin (P.size i)) (hjk : j ≤ k) :
    x (P.index i k) - x (P.index i j) ≤ (r : ℝ) * t := by
  refine (sub_le_mul_of_adjacent_le (fun j => x (P.index i j)) t
    (fun j k h => by linarith [hx i j k h]) j k hjk).trans ?_
  apply mul_le_mul_of_nonneg_right _ ht
  exact_mod_cast (Nat.sub_le _ _).trans (k.isLt.le.trans (block_size_le P i))

/-- Across an adjacent pair inside a block, every crossing root is contracted by the
gap at that pair, up to the loss allowed by the chamber inequalities. -/
theorem exp_sub_le_of_blockSiegel_crossing (P : BlockShape r) {x : Fin r → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ blockSiegelChamber P t)
    (i : Fin P.length) (a j k b : Fin (P.size i)) (haj : a ≤ j) (hkb : k ≤ b) :
    Real.exp (x (P.index i b) - x (P.index i a)) ≤
      Real.exp (2 * r * t) * Real.exp (-(x (P.index i j) - x (P.index i k))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [block_log_sub_le P ht hx i a j haj, block_log_sub_le P ht hx i k b hkb]

/-- Bounded block sums and the largest adjacent gap bound the sup norm of all
logarithmic diagonal coordinates in the chamber. -/
theorem norm_le_of_blockSiegelChamber (P : BlockShape r) {x : Fin r → ℝ} {t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hx : x ∈ blockSiegelChamber P t)
    (hSum : ∀ i, |∑ j, x (P.index i j)| ≤ B) :
    ‖x‖ ≤ B + r * (t + blockAdjacentLogGap P x) := by
  let g := blockAdjacentLogGap P x
  have hg : 0 ≤ g := blockAdjacentLogGap_nonneg P x
  let D := (r : ℝ) * (t + g)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (add_nonneg ht hg)
  have hpair (i : Fin P.length) (j k : Fin (P.size i)) (hjk : j ≤ k) :
      |x (P.index i k) - x (P.index i j)| ≤ D := by
    have h₁ := block_log_sub_le P ht hx i j k hjk
    have h₂ := sub_le_mul_of_adjacent_le (fun j => -x (P.index i j)) g
      (fun a b hab => by
        have h := sub_le_blockAdjacentLogGap P x i a b hab
        dsimp [g]
        linarith) j k hjk
    have hle : ((k.val - j.val : ℕ) : ℝ) ≤ r := by
      exact_mod_cast (Nat.sub_le _ _).trans (k.isLt.le.trans (block_size_le P i))
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hle hg)
    dsimp [D]
    rw [mul_add]
    have h₄ : 0 ≤ (r : ℝ) * g := mul_nonneg (Nat.cast_nonneg _) hg
    have h₅ : 0 ≤ (r : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hB hD)).mpr
  intro l
  obtain ⟨⟨i, j⟩, rfl⟩ := P.indexEquiv.surjective l
  change |x (P.index i j)| ≤ B + D
  have hn : (1 : ℝ) ≤ P.size i := by
    exact_mod_cast (show 1 ≤ P.size i from Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt))
  have hcalc : (P.size i : ℝ) * x (P.index i j) =
      (∑ k, (x (P.index i j) - x (P.index i k))) + ∑ k, x (P.index i k) := by
    simp [Finset.sum_sub_distrib]
  have hprod : (P.size i : ℝ) * |x (P.index i j)| ≤ P.size i * D + B := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (P.size i) : (0 : ℝ) ≤ P.size i),
      ← abs_mul, hcalc]
    refine (abs_add_le ..).trans (add_le_add ?_ (hSum i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin (P.size i), D := Finset.sum_le_sum fun k _ => by
        rcases le_total k j with h | h
        · exact hpair i k j h
        · rw [abs_sub_comm]
          exact hpair i j k h
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn)
  linarith [mul_nonneg (sub_nonneg.mpr hn) hB]

variable (F : Type u) [Field F] [NumberField F]

/-- The height of the positive diagonal grows at most exponentially in its
logarithmic coordinates, with rate the field degree. -/
theorem height_positiveDiagonal_le (hr : 0 < r) (x : Fin r → ℝ) :
    AdelicMatrixHeight.height F r (positiveDiagonal F r (Multiplicative.ofAdd x)) ≤
      (r : ℝ) ^ Module.finrank ℚ F * Real.exp ((Module.finrank ℚ F : ℝ) * ‖x‖) := by
  have hx (j : Fin r) : |x j| ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl j
  calc
    _ ≤ ((r : ℝ) * Real.exp ‖x‖) ^ (∑ v : InfinitePlace F, v.mult) := by
      refine AdelicSiegelFactors.height_diagonalMatrix_full_le F hr
        (fun j => PositiveRealTorus.expUnit (x j)) ?_ ?_
      · intro j
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hx j))
      · intro j
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hx j))
    _ = _ := by rw [InfinitePlace.sum_mult_eq, mul_pow, Real.exp_nat_mul]

/-- Compact outer factors change the exponential height bound by a fixed constant. -/
theorem exists_height_mul_positiveDiagonal_le (hr : 0 < r) {L R : Set (AdelicGL F r)}
    (hL : IsCompact L) (hR : IsCompact R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l ∈ L, ∀ k ∈ R, ∀ x : Fin r → ℝ,
      AdelicMatrixHeight.height F r (l * positiveDiagonal F r (Multiplicative.ofAdd x) * k) ≤
        C * Real.exp ((Module.finrank ℚ F : ℝ) * ‖x‖) := by
  let H := AdelicMatrixHeight.height F r
  obtain ⟨cL, hcL⟩ := (hL.image (AdelicMatrixHeight.continuous_height F hr)).bddAbove
  obtain ⟨cR, hcR⟩ := (hR.image (AdelicMatrixHeight.continuous_height F hr)).bddAbove
  let C := (max 1 cL * max 1 cR) * (r : ℝ) ^ Module.finrank ℚ F
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨C, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
    (one_le_pow₀ hr₁), ?_⟩
  intro l hl k hk x
  let a := positiveDiagonal F r (Multiplicative.ofAdd x)
  have hp (g : AdelicGL F r) : 0 ≤ H g :=
    zero_le_one.trans (AdelicMatrixHeight.one_le_height F r hr g)
  have h₁ : H l ≤ max 1 cL := (hcL ⟨l, hl, rfl⟩).trans (le_max_right ..)
  have h₂ : H k ≤ max 1 cR := (hcR ⟨k, hk, rfl⟩).trans (le_max_right ..)
  change H (l * a * k) ≤ _
  calc
    H (l * a * k) ≤ H (l * a) * H k := AdelicMatrixHeight.height_mul_le F r hr _ _
    _ ≤ (H l * H a) * H k :=
      mul_le_mul_of_nonneg_right (AdelicMatrixHeight.height_mul_le F r hr ..) (hp k)
    _ ≤ (max 1 cL * ((r : ℝ) ^ Module.finrank ℚ F *
        Real.exp ((Module.finrank ℚ F : ℝ) * ‖x‖))) * max 1 cR :=
      mul_le_mul (mul_le_mul h₁ (height_positiveDiagonal_le F hr x) (hp a)
        (zero_le_one.trans (le_max_left ..))) h₂ (hp k)
        (mul_nonneg (zero_le_one.trans (le_max_left ..))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)))
    _ = _ := by dsimp [C]; ring

end Langlands.Global.PrimitiveAdelicHeight
