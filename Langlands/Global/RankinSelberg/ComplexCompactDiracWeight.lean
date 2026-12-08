import Langlands.Global.RankinSelberg.ComplexCompactDiracTransfer
import Langlands.Global.RankinSelberg.RealCompactDiracWeight

/-! # Concentration of the complex compact Dirac weight -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealCompactDirac (growthExponent growthExponent_nonneg rpow_le_of_le_of_inv_le)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ

/-- The absolute value of the ratio of successive trailing principal minors. -/
def cornerRatio (X : Mat) (l : ℕ) : ℝ := ‖corner X l / corner X (l + 1)‖

theorem cornerRatio_bounds (k : U) (hQ : 0 < cornerProduct k.val) (l : ℕ) :
    cornerProduct k.val ≤ cornerRatio k.val l ∧
      cornerRatio k.val l ≤ (cornerProduct k.val)⁻¹ := by
  have hden := cornerProduct_le_corner k (l + 1)
  have hpos := hQ.trans_le hden
  rw [cornerRatio, norm_div]
  constructor
  · rw [le_div_iff₀ hpos]
    exact (mul_le_of_le_one_right hQ.le (norm_corner_le_one k (l + 1))).trans
      (cornerProduct_le_corner k l)
  · rw [div_le_iff₀ hpos]
    calc
      ‖corner k.val l‖ ≤ 1 := norm_corner_le_one k l
      _ = (cornerProduct k.val)⁻¹ * cornerProduct k.val := (inv_mul_cancel₀ hQ.ne').symm
      _ ≤ (cornerProduct k.val)⁻¹ * ‖corner k.val (l + 1)‖ := by gcongr

theorem cornerRatio_pos (k : U) (hQ : 0 < cornerProduct k.val) (l : ℕ) :
    0 < cornerRatio k.val l :=
  hQ.trans_le (cornerRatio_bounds k hQ l).1

theorem norm_angularPolynomial_le_one (ds : List ComplexCharacterData) (k : U) :
    ‖angularPolynomial ds k.val‖ ≤ 1 := by
  rw [angularPolynomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul
    (pow_le_one₀ (norm_nonneg _) (norm_corner_le_one k l))
    (pow_le_one₀ (norm_nonneg _) (norm_corner_le_one k l)) (by positivity) zero_le_one

/-- The product of powers of the corner ratios. -/
def ratioProduct (s : Fin n → ℂ) (X : Mat) : ℂ :=
  ∏ l : Fin n, (cornerRatio X l : ℂ) ^ s l

/-- The compact weight after cancellation of the diagonal phase. -/
def weight (ds : List ComplexCharacterData) (m : ℕ) (s : Fin n → ℂ) (k : U) : ℂ :=
  ((‖angularPolynomial ds k.val‖ * cornerProduct k.val ^ (2 * m) : ℝ) : ℂ) *
    ratioProduct s k.val

theorem norm_ratioProduct_le (s : Fin n → ℂ) (k : U) (hQ : 0 < cornerProduct k.val) :
    ‖ratioProduct s k.val‖ ≤ (cornerProduct k.val)⁻¹ ^ growthExponent s := by
  rw [ratioProduct, norm_prod, growthExponent, Real.rpow_sum_of_pos (inv_pos.2 hQ)]
  gcongr with l _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (cornerRatio_pos k hQ l)]
  obtain ⟨hl, hu⟩ := cornerRatio_bounds k hQ l
  exact rpow_le_of_le_of_inv_le (cornerRatio_pos k hQ l) hu
    ((inv_le_inv₀ (cornerRatio_pos k hQ l) hQ).2 hl)

theorem weight_of_cornerProduct_eq_zero (ds : List ComplexCharacterData) {m : ℕ}
    (hm : 1 ≤ m) (s : Fin n → ℂ) (k : U) (hQ : cornerProduct k.val = 0) :
    weight ds m s k = 0 := by
  rw [weight, hQ, zero_pow (by omega), mul_zero, Complex.ofReal_zero, zero_mul]

theorem norm_weight_le_pow (ds : List ComplexCharacterData) {m p : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℂ} (hq : growthExponent s + (p : ℝ) ≤ 2 * m) (k : U) :
    ‖weight ds m s k‖ ≤ cornerProduct k.val ^ p := by
  by_cases hQ : cornerProduct k.val = 0
  · rw [weight_of_cornerProduct_eq_zero ds hm s k hQ, norm_zero]
    positivity
  have hQpos : 0 < cornerProduct k.val := lt_of_le_of_ne (cornerProduct_nonneg k.val) (Ne.symm hQ)
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1 * cornerProduct k.val ^ (2 * m) * (cornerProduct k.val)⁻¹ ^ growthExponent s := by
      gcongr
      · exact norm_angularPolynomial_le_one ds k
      · exact norm_ratioProduct_le s k hQpos
    _ ≤ cornerProduct k.val ^ p := by
      rw [one_mul, Real.inv_rpow hQpos.le, ← Real.rpow_neg hQpos.le,
        ← Real.rpow_natCast, ← Real.rpow_add hQpos, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hQpos (cornerProduct_le_one k)
      push_cast
      linarith

theorem continuous_angularPolynomial (ds : List ComplexCharacterData) :
    Continuous (angularPolynomial (n := n) ds) := by
  unfold angularPolynomial
  exact continuous_finsetProd _ fun l _ =>
    ((continuous_corner l).pow _).mul ((Complex.continuous_conj.comp (continuous_corner l)).pow _)

private theorem continuousAt_ratioProduct (s : Fin n → ℂ) (k : U)
    (hQ : 0 < cornerProduct k.val) :
    ContinuousAt (fun x : U => ratioProduct s x.val) k := by
  have hc : ∀ l : ℕ, Continuous fun x : U => corner x.val l := fun l =>
    (continuous_corner l).comp continuous_subtype_val
  unfold ratioProduct ContinuousAt
  refine tendsto_finsetProd _ fun l _ => ?_
  have hden : corner k.val ((l : ℕ) + 1) ≠ 0 :=
    norm_pos_iff.mp (hQ.trans_le (cornerProduct_le_corner k _))
  have hratio : ContinuousAt (fun x : U => cornerRatio x.val l) k :=
    ((hc l).continuousAt.div (hc (l + 1)).continuousAt hden).norm
  have hbase : ContinuousAt (fun x : U => (cornerRatio x.val l : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp hratio
  exact (hbase.cpow (continuousAt_const (y := s l))
    (Complex.ofReal_mem_slitPlane.mpr (cornerRatio_pos k hQ l))).tendsto

theorem continuous_weight (ds : List ComplexCharacterData) {m : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℂ} (hq : growthExponent s + 1 ≤ 2 * m) :
    Continuous (weight ds m s) := by
  have hQcont : Continuous fun k : U => cornerProduct k.val :=
    continuous_cornerProduct.comp continuous_subtype_val
  refine continuous_iff_continuousAt.mpr fun k => ?_
  by_cases hk : cornerProduct k.val = 0
  · rw [ContinuousAt, weight_of_cornerProduct_eq_zero ds hm s k hk,
      tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun x => norm_nonneg _) (fun x => by
      simpa only [pow_one] using norm_weight_le_pow ds hm (p := 1) (by simpa using hq) x)
      (by simpa only [hk] using (hQcont.continuousAt (x := k)).tendsto)
  · have hk' : 0 < cornerProduct k.val := lt_of_le_of_ne (cornerProduct_nonneg k.val) (Ne.symm hk)
    have hP : Continuous (fun x : U => ‖angularPolynomial ds x.val‖) :=
      ((continuous_angularPolynomial ds).comp continuous_subtype_val).norm
    exact (Complex.continuous_ofReal.comp (hP.mul (hQcont.pow _))).continuousAt.mul
      (continuousAt_ratioProduct s k hk')

theorem weight_of_cornerProduct_eq_one (ds : List ComplexCharacterData) (m : ℕ)
    (s : Fin n → ℂ) (k : U) (hQ : cornerProduct k.val = 1) :
    weight ds m s k = 1 := by
  have hc (l : ℕ) : ‖corner k.val l‖ = 1 :=
    le_antisymm (norm_corner_le_one k l) (hQ ▸ cornerProduct_le_corner k l)
  have hp : ‖angularPolynomial ds k.val‖ = 1 := by
    simp [angularPolynomial, norm_prod, norm_pow, hc]
  simp [weight, ratioProduct, cornerRatio, hc, hQ, hp]

theorem weight_add (ds : List ComplexCharacterData) (m d : ℕ) (s : Fin n → ℂ) (k : U) :
    weight ds (m + d) s k =
      (cornerProduct k.val ^ (2 * d) : ℝ) * weight ds m s k := by
  rw [weight, weight, Nat.mul_add, pow_add]
  push_cast
  ring

/-! ## Nonvanishing of the mass -/

private theorem exists_cutoff {Q : U → ℝ} {w : U → ℂ} (hQ : Continuous Q) (hw : Continuous w)
    (hQ1 : ∀ k, Q k ≤ 1) (hmax : ∀ k, Q k = 1 → w k = 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ k, a < Q k → 1 / 2 ≤ (w k).re := by
  let B : Set U := {k | (w k).re ≤ 1 / 2}
  have hBc : IsCompact B := (isClosed_le (Complex.continuous_re.comp hw) continuous_const).isCompact
  by_cases hB : B.Nonempty
  · obtain ⟨k₀, hk₀, hmax₀⟩ := hBc.exists_isMaxOn hB hQ.continuousOn
    have hlt : Q k₀ < 1 := lt_of_le_of_ne (hQ1 k₀) fun he => by
      have hbad : (w k₀).re ≤ 1 / 2 := hk₀
      rw [hmax k₀ he, Complex.one_re] at hbad
      norm_num at hbad
    refine ⟨max (1 / 2) (Q k₀), by positivity, max_lt (by norm_num) hlt, fun k hk => ?_⟩
    by_contra! h
    exact (not_lt_of_ge (hmax₀ h.le)) ((le_max_right _ _).trans_lt hk)
  · exact ⟨1 / 2, by norm_num, by norm_num, fun k _ =>
      le_of_not_ge (fun hk => hB ⟨k, hk⟩)⟩

/-- For sufficiently large powers of the corner product, the weight has positive real mass. -/
theorem exists_re_integral_weight_pos (ds : List ComplexCharacterData) (s : Fin n → ℂ) :
    ∃ M₀ : ℕ, ∀ m, M₀ ≤ m → 0 < (∫ k, weight ds m s k ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n).re := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (growthExponent s + 1)
  have hm₀pos : 1 ≤ m₀ := by exact_mod_cast (show (1 : ℝ) ≤ m₀ by linarith [growthExponent_nonneg s])
  let Q : U → ℝ := fun k => cornerProduct k.val
  let w : U → ℂ := weight ds m₀ s
  have hQ : Continuous Q := continuous_cornerProduct.comp continuous_subtype_val
  have hw : Continuous w := continuous_weight ds hm₀pos (by linarith)
  have hw1 (k : U) : ‖w k‖ ≤ 1 := by
    have hq : growthExponent s + ((0 : ℕ) : ℝ) ≤ 2 * m₀ := by
      simp only [Nat.cast_zero, add_zero]
      linarith [Nat.cast_nonneg (α := ℝ) m₀]
    simpa only [pow_zero] using norm_weight_le_pow ds hm₀pos (p := 0) hq k
  obtain ⟨a, ha0, ha1, ha⟩ := exists_cutoff hQ hw cornerProduct_le_one
    (weight_of_cornerProduct_eq_one ds m₀ s)
  let b := (a + 1) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb0 := ha0.trans hab
  have hb1 : b < 1 := by dsimp [b]; linarith
  let A : Set U := {k | b < Q k}
  have hA : IsOpen A := isOpen_lt continuous_const hQ
  have hA1 : (1 : U) ∈ A := by simpa [A, Q, cornerProduct_one] using hb1
  let μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
  have hμA : 0 < μ.real A :=
    ENNReal.toReal_pos (hA.measure_pos μ ⟨1, hA1⟩).ne' (measure_ne_top μ A)
  have hr : (a / b) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hb0).2 hab) (by decide)
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (half_pos hμA) hr
  refine ⟨m₀ + D, fun m hm => ?_⟩
  let d := m - m₀
  have hmd : m = m₀ + d := (Nat.add_sub_of_le ((Nat.le_add_right _ _).trans hm)).symm
  have hd : D ≤ d := Nat.le_sub_of_add_le (by simpa only [add_comm D m₀] using hm)
  let c₁ := b ^ (2 * d) / 2
  let c₂ := a ^ (2 * d)
  have hc : c₂ < c₁ * μ.real A := by
    have hpow : ((a / b) ^ 2) ^ d < μ.real A / 2 :=
      (pow_le_pow_of_le_one (by positivity) hr.le hd).trans_lt hD
    rw [← pow_mul, div_pow, div_lt_iff₀ (by positivity : 0 < b ^ (2 * d))] at hpow
    dsimp [c₁, c₂]
    linarith
  have hW (k : U) : (weight ds m s k).re = Q k ^ (2 * d) * (w k).re := by
    rw [hmd, weight_add, Complex.re_ofReal_mul]
  have hpt (k : U) :
      c₁ * A.indicator (fun _ => (1 : ℝ)) k - c₂ ≤ (weight ds m s k).re := by
    rw [hW]
    have hQ0 : 0 ≤ Q k := cornerProduct_nonneg _
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
    by_cases hk : k ∈ A
    · have hbk : b < Q k := hk
      rw [Set.indicator_of_mem hk, mul_one]
      have h := mul_le_mul (pow_le_pow_left₀ hb0.le hbk.le (2 * d)) (ha k (hab.trans hbk))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (pow_nonneg hQ0 _)
      dsimp [c₁]
      linarith
    · rw [Set.indicator_of_notMem hk, mul_zero, zero_sub]
      by_cases hka : a < Q k
      · have : 0 ≤ Q k ^ (2 * d) * (w k).re :=
          mul_nonneg (pow_nonneg hQ0 _) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha k hka))
        linarith
      · have hre : -1 ≤ (w k).re := by
          linarith [(abs_le.mp (Complex.abs_re_le_norm (w k))).1, hw1 k]
        calc
          -c₂ ≤ -(Q k ^ (2 * d)) := neg_le_neg (pow_le_pow_left₀ hQ0 (le_of_not_gt hka) _)
          _ = Q k ^ (2 * d) * (-1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hre (pow_nonneg hQ0 _)
  have hWint : Integrable (weight ds m s) μ := by
    have hle : m₀ ≤ m := (Nat.le_add_right _ _).trans hm
    have hle' : (m₀ : ℝ) ≤ m := by exact_mod_cast hle
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_weight ds (hm₀pos.trans hle) (s := s) (by linarith))
      (HasCompactSupport.of_compactSpace _)
  have hi := ((integrable_const (1 : ℝ)).indicator hA.measurableSet).const_mul c₁ (μ := μ)
  have hmono := integral_mono (hi.sub (integrable_const c₂)) hWint.re hpt
  change (∫ k, (c₁ * A.indicator (fun _ => (1 : ℝ)) k - c₂) ∂μ) ≤
    ∫ k, (weight ds m s k).re ∂μ at hmono
  have hre : (∫ k, (weight ds m s k).re ∂μ) = (∫ k, weight ds m s k ∂μ).re :=
    integral_re hWint
  rw [integral_sub hi (integrable_const c₂), integral_const_mul,
    integral_indicator_const (1 : ℝ) hA.measurableSet, integral_const, hre] at hmono
  simp only [smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have hc' : c₂ < c₁ * (μ A).toReal := hc
  linarith

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
