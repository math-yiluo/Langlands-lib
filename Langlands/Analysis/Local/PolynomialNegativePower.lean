import Langlands.Analysis.Local.PolynomialSublevelMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Polynomial

/-! # Uniform negative-power integrals of univariate polynomials -/

noncomputable section

namespace Langlands.Analysis

open Filter MeasureTheory Metric Polynomial Set _root_.Topology
open scoped ENNReal

universe u

private theorem exists_pos_rpow_neg_lt_two {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ b ^ (-δ) < 2 := by
  have hcont : Continuous (fun δ : ℝ => b ^ (-δ)) :=
    (Real.continuous_const_rpow hb.ne').comp continuous_neg
  have h0 : (0 : ℝ) ∈ {δ : ℝ | b ^ (-δ) < 2} := by simp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hcont continuous_const).mem_nhds h0)
  refine ⟨r / 2, half_pos hr, hsub ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

private theorem exists_geometric_layer {L b t : ℝ} (hL : 0 < L) (hb' : b < 1)
    (ht : 0 < t) (htL : t ≤ L) : ∃ n : ℕ, t ≤ L * b ^ n ∧ L * b ^ (n + 1) < t := by
  have he : ∃ n : ℕ, L * b ^ n < t := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ht hL) hb'
    exact ⟨n, by rwa [mul_comm, ← lt_div_iff₀ hL]⟩
  have hf := Nat.find_spec he
  rcases hk : Nat.find he with _ | n
  · rw [hk, pow_zero, mul_one] at hf
    exact (not_lt_of_ge htL hf).elim
  · rw [hk] at hf
    refine ⟨n, le_of_not_gt (Nat.find_min he ?_), hf⟩
    rw [hk]
    exact Nat.lt_succ_self _

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F]

/-- In fixed degree and with a positive lower bound on the leading coefficient norm,
some small negative power of the value norm has uniformly bounded integral on compact sets. -/
def PolynomialNegativePowerStatement (F : Type u) [NontriviallyNormedField F]
    [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] : Prop :=
  ∀ (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ) (c : ℝ), 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set F, IsCompact K → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ p : F[X], p.natDegree = d → c ≤ ‖p.leadingCoeff‖ →
        (∫⁻ x in K, ENNReal.ofReal (‖p.eval x‖ ^ (-δ)) ∂μ) ≤ M

theorem polynomialNegativePower : PolynomialNegativePowerStatement F := by
  intro μ _ d c hc
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt_one F
  let L := c / 2
  have hL : 0 < L := half_pos hc
  let b := ‖a‖ ^ (d + 1)
  have hb : 0 < b := pow_pos ha _
  have hb' : b < 1 := pow_lt_one₀ ha.le ha' (Nat.succ_ne_zero _)
  obtain ⟨δ, hδ, hδb⟩ := exists_pos_rpow_neg_lt_two hb
  let q : ℝ≥0∞ := ENNReal.ofReal (b ^ (-δ))
  let D : ℝ≥0∞ := ENNReal.ofReal (L ^ (-δ))
  let W := (d : ℝ≥0∞) * μ (closedBall (0 : F) 1)
  let r := q * (2 : ℝ≥0∞)⁻¹
  have hr : r < 1 := by
    have h₂ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [show r = q * (2 : ℝ≥0∞)⁻¹ from rfl, h₂, show q = ENNReal.ofReal (b ^ (-δ)) from rfl,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith [hδb])
  have hSum : (∑' n : ℕ, r ^ n) < ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    exact tsub_pos_of_lt hr
  have hW : W < ∞ := ENNReal.mul_lt_top (by simp) (isCompact_closedBall _ _).measure_lt_top
  have hD : D < ∞ := ENNReal.ofReal_lt_top
  have hq : q < ∞ := ENNReal.ofReal_lt_top
  refine ⟨δ, hδ, fun K hK => ⟨D * μ K + D * q * W * (∑' n : ℕ, r ^ n), ?_, ?_⟩⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hD hK.measure_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hq) hW) hSum⟩
  intro p hpdeg hplc
  have hp : p ≠ 0 := fun h => (hc.trans_le hplc).ne' (by simp [h])
  let S (n : ℕ) := {x : F | ‖p.eval x‖ ≤ L * b ^ n}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (isClosed_le p.continuous.norm continuous_const).measurableSet
  have hμS (n : ℕ) : μ (S n) ≤ W * (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hn : b ^ n ≤ (‖a‖ ^ n) ^ d := by
      have hpow : b ^ n = (‖a‖ ^ n) ^ (d + 1) := by
        simp only [b, ← pow_mul, mul_comm (d + 1) n]
      rw [hpow, pow_succ]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha.le ha'.le)
    have hlt : L * b ^ n < ‖p.leadingCoeff‖ * (‖a‖ ^ n) ^ p.natDegree := by
      rw [hpdeg]
      exact (mul_le_mul_of_nonneg_left hn hL.le).trans_lt
        (mul_lt_mul_of_pos_right ((half_lt_self hc).trans_le hplc) (pow_pos (pow_pos ha _) _))
    have h := polynomialSublevelMeasure μ a ha ha' p hp n (L * b^n) hlt
    rw [hpdeg, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n), ← mul_assoc] at h
    exact h
  let G (n : ℕ) := (S n).indicator (fun _ => D * q * q ^ n)
  have hG (n : ℕ) : Measurable (G n : F → ℝ≥0∞) := measurable_const.indicator (hS n)
  have hDom (x : F) : ENNReal.ofReal (‖p.eval x‖ ^ (-δ)) ≤ D + ∑' n, G n x := by
    by_cases hzero : ‖p.eval x‖ = 0
    · simp [hzero, Real.zero_rpow (neg_ne_zero.mpr hδ.ne')]
    by_cases hx : ‖p.eval x‖ ≤ L
    · obtain ⟨n, hxn, hnx⟩ := exists_geometric_layer hL hb' (by positivity) hx
      have hC : ENNReal.ofReal ((L * b ^ (n + 1)) ^ (-δ)) = D * q * q ^ n := by
        rw [Real.mul_rpow hL.le (pow_nonneg hb.le _), ← Real.rpow_pow_comm hb.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), ENNReal.ofReal_pow (Real.rpow_nonneg hb.le _),
          pow_succ', mul_assoc]
      have hle : ENNReal.ofReal (‖p.eval x‖ ^ (-δ)) ≤ G n x := by
        have hmem : x ∈ S n := hxn
        rw [show G n x = D * q * q ^ n from indicator_of_mem hmem _, ← hC]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hnx.le (by linarith))
      calc
        _ ≤ G n x := hle
        _ ≤ ∑' m, G m x := ENNReal.le_tsum (f := fun m : ℕ => G m x) n
        _ ≤ _ := le_add_self
    · have hle := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hL (le_of_not_ge hx) (by linarith : -δ ≤ 0))
      exact hle.trans le_self_add
  calc
    _ ≤ ∫⁻ x in K, D + ∑' n, G n x ∂μ := lintegral_mono hDom
    _ = D * μ K + ∑' n, ∫⁻ x in K, G n x ∂μ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_tsum (fun n => (hG n).aemeasurable)]
    _ ≤ D * μ K + ∑' n, (D * q * W) * r ^ n := by
      apply add_le_add le_rfl
      apply ENNReal.tsum_le_tsum
      intro n
      rw [show G n = (S n).indicator (fun _ => D * q * q ^ n) from rfl,
        lintegral_indicator_const (hS n)]
      have hm := (Measure.restrict_le_self (s := K) (μ := μ) (S n)).trans (hμS n)
      calc
        _ ≤ (D * q * q ^ n) * (W * (2 : ℝ≥0∞)⁻¹ ^ n) := mul_le_mul' le_rfl hm
        _ = _ := by rw [show r = q * (2 : ℝ≥0∞)⁻¹ from rfl, mul_pow]; ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left]

end Langlands.Analysis
