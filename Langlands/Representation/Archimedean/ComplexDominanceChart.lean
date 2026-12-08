import Langlands.Representation.Archimedean.ComplexBlockLimitSum

/-! # Gram estimates at a cut in a complex principal series -/

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Operator ComplexOrder

namespace Langlands.Archimedean.ComplexDominance

open ComplexBlockChart ComplexBlockParabolic ComplexBlockLimit ComplexPartialJacquet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {a k : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}

/-- The power of the squared Gram determinant for two adjacent inducing exponents. -/
def gramExponent (e : ℕ → ℂ) (l : ℕ) : ℝ :=
  (e (l + 1)).re - (e l).re - 1

private theorem gramExponent_dual_add (e : ℕ → ℂ) (l : ℕ) :
    gramExponent (fun i => -e i) l + gramExponent e l = -2 := by
  simp only [gramExponent, Complex.neg_re]
  ring

private def chartWeight (e : ℕ → ℂ) (X : Matrix (Fin (k + 1)) (Fin a) ℂ) : ℝ :=
  (∏ l : Fin a, colGram X l ^ gramExponent e l) *
    ∏ j : Fin k, rowGram X j.succ ^ gramExponent e (a + j)

private theorem chartWeight_nonneg (e : ℕ → ℂ) (X : Matrix (Fin (k + 1)) (Fin a) ℂ) :
    0 ≤ chartWeight e X :=
  mul_nonneg
    (Finset.prod_nonneg fun l _ =>
      Real.rpow_nonneg (zero_le_one.trans (one_le_colGram X l)) _)
    (Finset.prod_nonneg fun j _ =>
      Real.rpow_nonneg (zero_le_one.trans (one_le_rowGram X j.succ)) _)

private theorem norm_le_chartWeight (hχ : IsPhasePower χ e)
    {h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ)
    {C : ℝ} (hC : ∀ κ ∈ unitaryCompact ℂ (a + (k + 1)), ‖h κ‖ ≤ C)
    (X : Matrix (Fin (k + 1)) (Fin a) ℂ) {κ : Langlands.GeneralLinear (a + (k + 1)) ℂ}
    (hκ : κ ∈ unitaryCompact ℂ (a + (k + 1))) :
    ‖h (blockLowerGL X * κ)‖ ≤ C * chartWeight e X := by
  let σ : ℕ → ℝ := fun l => 2 * ((e l).re + (((a + (k + 1) : ℕ) : ℝ) - 1) / 2 - (l : ℝ))
  have hσ (l : ℕ) : (σ (l + 1) - σ l) / 2 = gramExponent e l := by
    simp only [σ, gramExponent, Nat.cast_add, Nat.cast_one]
    ring
  have h := norm_le_gram (N := a + k) (σ := σ) hh.2
    (fun z => norm_principalSeriesCharacter hχ _ z) hC (blockLowerGL (a := a) (k := k + 1) X)
    (by rw [blockLowerGL_val]; exact gramRe_blockLower_zero X) hκ
  simp_rw [hσ] at h
  refine h.trans (le_of_eq (congrArg (C * ·) ?_))
  rw [Fin.prod_univ_add, chartWeight]
  simp only [Fin.val_castAdd, Fin.val_natAdd, blockLowerGL_val]
  congr 1
  · exact Finset.prod_congr rfl fun l _ => by rw [gramRe_blockLower_col]
  · exact Finset.prod_congr rfl fun j _ => by
      rw [show a + (j : ℕ) + 1 = a + ((j : ℕ) + 1) by omega, gramRe_blockLower_row]

/-- A standard vector with decreasing real exponents is bounded on the opposite block chart by any
bound on its compact restriction. -/
theorem norm_chart_le_of_ordered (hχ : IsPhasePower χ e)
    (hord : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    {h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ)
    {C : ℝ} (hC : ∀ κ ∈ unitaryCompact ℂ (a + (k + 1)), ‖h κ‖ ≤ C)
    (X : Matrix (Fin (k + 1)) (Fin a) ℂ) {κ : Langlands.GeneralLinear (a + (k + 1)) ℂ}
    (hκ : κ ∈ unitaryCompact ℂ (a + (k + 1))) :
    ‖h (blockLowerGL X * κ)‖ ≤ C := by
  have hC0 := (norm_nonneg _).trans (hC 1 (unitaryCompact ℂ _).one_mem)
  refine (norm_le_chartWeight hχ hh hC X hκ).trans (mul_le_of_le_one_right hC0 ?_)
  have hc : (∏ l : Fin a, colGram X l ^ gramExponent e l) ≤ 1 :=
    Finset.prod_le_one₀
      (fun l _ => Real.rpow_nonneg (zero_le_one.trans (one_le_colGram X l)) _)
      (fun l _ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_colGram X l) (by
        have := hord l (by omega)
        unfold gramExponent
        linarith))
  have hr : (∏ j : Fin k, rowGram X j.succ ^ gramExponent e (a + j)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun j _ => Real.rpow_nonneg (zero_le_one.trans (one_le_rowGram X j.succ)) _)
      (fun j _ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_rowGram X j.succ) (by
        have := hord (a + j) (by omega)
        unfold gramExponent
        linarith))
  exact (mul_le_mul hc hr
    (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (zero_le_one.trans (one_le_rowGram X j.succ)) _)
    zero_le_one).trans_eq (one_mul 1)

private theorem rpow_pair_le {A B v w : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A) (hsum : v + w = -2) :
    B ^ v * A ^ w ≤ A ^ max w (-2) := by
  have hA := hB.trans hBA
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  by_cases hv : 0 ≤ v
  · calc
      _ ≤ A ^ v * A ^ w := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans hB) hBA hv) (Real.rpow_nonneg hA0.le _)
      _ = A ^ (-2 : ℝ) := by rw [← Real.rpow_add hA0, hsum]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA (le_max_right _ _)
  · calc
      _ ≤ 1 * A ^ w := mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hB (le_of_not_ge hv)) (Real.rpow_nonneg hA0.le _)
      _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hA (le_max_left _ _)

private theorem rpow_pair_le_shift {A B v w K δ : ℝ} (hB : 1 ≤ B) (hBA : B ≤ A)
    (hAB : A ≤ K * B) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsum : v + w = -2) :
    B ^ v * A ^ w ≤ K ^ δ * A ^ max (w - δ) (-2) := by
  have hA0 : 0 < A := zero_lt_one.trans_le (hB.trans hBA)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  calc
    _ = (B ^ v * A ^ (w - δ)) * A ^ δ := by
      rw [mul_assoc, ← Real.rpow_add hA0, sub_add_cancel]
    _ ≤ (B ^ v * A ^ (w - δ)) * (K * B) ^ δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA0.le hAB hδ)
        (mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hA0.le _))
    _ = K ^ δ * (B ^ (v + δ) * A ^ (w - δ)) := by
      rw [Real.mul_rpow hK hB0.le, Real.rpow_add hB0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_pair_le hB hBA (v := v + δ) (w := w - δ) (by linarith)) (Real.rpow_nonneg hK _)

private theorem colGram_le_scaled (X : Matrix (Fin (k + 1)) (Fin a) ℂ) {s : ℝ}
    (hs : 1 ≤ s) (l : Fin a) :
    colGram X l ≤ (s ^ 2) ^ a * colGram (((s⁻¹ : ℝ) : ℂ) • X) l := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hinv : s ^ 2 * s⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow]
  let P := Matrix.posSemidef_conjTranspose_mul_self (colsUpTo X l)
  rw [colGram_eq, colGram_smul, re_det_one_add_smul P, re_det_one_add_smul P]
  calc
    _ ≤ ∏ i, s ^ 2 * (1 + s⁻¹ ^ 2 * P.1.eigenvalues i) := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · simpa using zero_le_one.trans (le_add_of_nonneg_right (P.eigenvalues_nonneg i))
      · simp only [one_mul, mul_add, mul_one, ← mul_assoc, hinv]
        linarith
    _ = (s ^ 2) ^ ((l : ℕ) + 1) * ∏ i, (1 + s⁻¹ ^ 2 * P.1.eigenvalues i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs2 (by omega))
      (Finset.prod_nonneg fun i _ => by positivity [P.eigenvalues_nonneg i])

/-- Column powers for the common integrable envelope. A positive shift also yields an envelope when
the real exponents tie across the cut. -/
def chartEnvelope (e : ℕ → ℂ) (δ : ℝ) (l : Fin a) : ℝ :=
  max (gramExponent e l - δ) (-2)

theorem chartEnvelope_tail (e : ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hord : ∀ l < a, (e (l + 1)).re ≤ (e l).re)
    (hgap : ∀ l, l + 1 = a → (e (l + 1)).re - (e l).re < δ) :
    ∀ j : Fin a, ∑ l : Fin a, (if j ≤ l then chartEnvelope e δ l + 1 else 0) < 0 := by
  let e' : ℕ → ℂ := fun l => e l - (l : ℂ) * (δ : ℂ)
  have hd (l : ℕ) : (e' (l + 1)).re - (e' l).re = (e (l + 1)).re - (e l).re - δ := by
    simp only [e', Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      Complex.add_re, Complex.one_re]
    ring
  have h := tail_max (e := e')
    (fun l hl => sub_nonpos.mp (by rw [hd]; linarith [hord l hl]))
    (fun l hl => sub_neg.mp (by rw [hd]; linarith [hgap l hl]))
  intro j
  refine (Finset.sum_congr rfl fun l _ => ?_).trans_lt (h j)
  simp only [chartEnvelope, gramExponent, ← sub_right_comm _ δ 1, ← hd]

/-- The normalized integrand at any cut is bounded by the column envelope and a real power of the
diagonal scale. The power is zero at a strict cut when the shift is zero. -/
theorem norm_Φ_le_shift (hχ : IsPhasePower χ e)
    (hord : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    {u h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ))
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ)
    {Cu Ch : ℝ} (hCu : ∀ κ ∈ unitaryCompact ℂ (a + (k + 1)), ‖u κ‖ ≤ Cu)
    (hCh : ∀ κ ∈ unitaryCompact ℂ (a + (k + 1)), ‖h κ‖ ≤ Ch)
    {s δ : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (κ₁ : unitaryCompact ℂ a) (κ₂ : unitaryCompact ℂ (k + 1)) (Y : Fin (k + 1) → Fin a → ℂ) :
    ‖Φ u h s κ₁ κ₂ Y‖ ≤ (Cu * Ch * s ^ (2 * (a : ℝ) * (a : ℝ) * δ)) *
      blockChartBound (chartEnvelope e δ) (Matrix.of Y) := by
  let X := Matrix.of Y
  let X' := (((s⁻¹ : ℝ) : ℂ) • X)
  let K := (s ^ 2) ^ a
  have hK : 0 ≤ K := by positivity
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht : |s⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hs0)]
    exact inv_le_one_of_one_le₀ hs
  have hκ := blockDiagGL_mem_unitaryCompact κ₁.2 κ₂.2
  have hCu0 := (norm_nonneg _).trans (hCu 1 (unitaryCompact ℂ _).one_mem)
  have hCh0 := (norm_nonneg _).trans (hCh 1 (unitaryCompact ℂ _).one_mem)
  have hu' := norm_le_chartWeight hχ.dual hu hCu X' hκ
  have hh' := norm_le_chartWeight hχ hh hCh X hκ
  have hc (l : Fin a) :
      colGram X' l ^ gramExponent (fun i => -e i) l * colGram X l ^ gramExponent e l ≤
        K ^ δ * colGram X l ^ chartEnvelope e δ l :=
    rpow_pair_le_shift (one_le_colGram X' l) (colGram_smul_le X ht l)
      (colGram_le_scaled X hs l) hK hδ (gramExponent_dual_add e l)
  have hr (j : Fin k) :
      rowGram X' j.succ ^ gramExponent (fun i => -e i) (a + j) *
        rowGram X j.succ ^ gramExponent e (a + j) ≤ (rowGram X j.succ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    refine (rpow_pair_le (one_le_rowGram X' j.succ) (rowGram_smul_le X ht j.succ)
      (gramExponent_dual_add e (a + j))).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (one_le_rowGram X j.succ) (max_le ?_ (by norm_num))
    have := hord (a + j) (by omega)
    unfold gramExponent
    linarith
  have hscale : (K ^ δ) ^ a = s ^ (2 * (a : ℝ) * (a : ℝ) * δ) := by
    simp only [K, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hs0.le]
    congr 1
    ring
  have hweight : chartWeight (fun i => -e i) X' * chartWeight e X ≤
      s ^ (2 * (a : ℝ) * (a : ℝ) * δ) * blockChartBound (chartEnvelope e δ) X := by
    unfold chartWeight blockChartBound
    rw [show ∀ m n p q : ℝ, m * n * (p * q) = (m * p) * (n * q) from fun _ _ _ _ => by ring,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_true, ite_false, one_mul]
    rw [← mul_assoc, ← hscale, show (K ^ δ) ^ a = ∏ _ : Fin a, K ^ δ by simp,
      ← Finset.prod_mul_distrib]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun l _ => ?_) fun l _ => hc l)
      (Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => hr j)
      (Finset.prod_nonneg fun j _ => ?_) (Finset.prod_nonneg fun l _ => ?_)
    · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_colGram X' l)) _)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_colGram X l)) _)
    · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_rowGram X' j.succ)) _)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_rowGram X j.succ)) _)
    · have h₁ := one_le_rowGram X' j.succ
      have h₂ := one_le_rowGram X j.succ
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans h₁) _)
        (Real.rpow_nonneg (zero_le_one.trans h₂) _)
    · exact mul_nonneg (Real.rpow_nonneg hK _)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_colGram X l)) _)
  unfold Φ
  rw [norm_mul]
  calc
    _ ≤ (Cu * chartWeight (fun i => -e i) X') * (Ch * chartWeight e X) :=
      mul_le_mul hu' hh' (norm_nonneg _) (mul_nonneg hCu0 (chartWeight_nonneg _ _))
    _ = (Cu * Ch) * (chartWeight (fun i => -e i) X' * chartWeight e X) := by ring
    _ ≤ _ := by
      rw [mul_assoc (Cu * Ch)]
      exact mul_le_mul_of_nonneg_left hweight (mul_nonneg hCu0 hCh0)

end Langlands.Archimedean.ComplexDominance
