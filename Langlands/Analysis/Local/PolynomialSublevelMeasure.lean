import Langlands.Analysis.Local.PolynomialSublevelCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Geometric decay of univariate polynomial sublevel measures -/

noncomputable section

namespace Langlands.Analysis

open Finset MeasureTheory Metric Polynomial Set
open scoped ENNReal

universe u

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F]

private theorem measure_closedBall_pow_le (μ : Measure F) [μ.IsAddHaarMeasure]
    (a : F) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1) (n : ℕ) :
    μ (closedBall 0 (‖a‖ ^ n)) ≤ (2 : ℝ≥0∞)⁻¹ ^ n * μ (closedBall 0 1) := by
  let B (n : ℕ) := closedBall (0 : F) (‖a‖ ^ n)
  have step (k : ℕ) : μ (B (k + 1)) ≤ (2 : ℝ≥0∞)⁻¹ * μ (B k) := by
    let D := closedBall (a ^ k) (‖a‖ ^ (k + 1))
    have hR : ‖a‖ ^ (k + 1) < ‖a‖ ^ k := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos ha _) ha'
    have h0 : dist (a ^ k) (0 : F) = ‖a‖ ^ k := by rw [dist_zero_right, norm_pow]
    have hDisj : Disjoint (B (k + 1)) D := by
      apply Set.disjoint_left.mpr
      intro x hx hDx
      have hh := IsUltrametricDist.dist_triangle_max (a ^ k) x (0 : F)
      have hx' : dist x (0 : F) ≤ ‖a‖ ^ (k + 1) := hx
      have hDx' : dist x (a ^ k) ≤ ‖a‖ ^ (k + 1) := hDx
      rw [h0, dist_comm (a ^ k) x] at hh
      exact hR.not_ge (hh.trans (max_le hDx' hx'))
    have hInc : B (k + 1) ∪ D ⊆ B k := by
      intro x hx
      rcases hx with hx | hx
      · exact closedBall_subset_closedBall hR.le hx
      · have hx' : dist x (a ^ k) ≤ ‖a‖ ^ (k + 1) := hx
        have hh := IsUltrametricDist.dist_triangle_max x (a ^ k) (0 : F)
        rw [h0] at hh
        exact hh.trans (max_le (hx'.trans hR.le) le_rfl)
    have hTwo := measure_mono (μ := μ) hInc
    rw [measure_union hDisj isClosed_closedBall.measurableSet] at hTwo
    change μ (B (k + 1)) + μ (closedBall (a ^ k) (‖a‖ ^ (k + 1))) ≤ μ (B k) at hTwo
    rw [Measure.addHaar_closedBall_center μ (a ^ k), ← two_mul] at hTwo
    calc
      μ (B (k + 1)) = (2 : ℝ≥0∞)⁻¹ * (2 * μ (B (k + 1))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * μ (B k) := mul_le_mul' le_rfl hTwo
  change μ (B n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n * μ (B 0)
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * μ (B k) := step k
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ k * μ (B 0)) := mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ', mul_assoc]

/-- The measure of a polynomial sublevel at a geometric sequence of thresholds
is bounded by the degree times a geometric sequence of ball volumes. -/
def PolynomialSublevelMeasureStatement (F : Type u) [NormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] : Prop :=
  ∀ (μ : Measure F) [μ.IsAddHaarMeasure] (a : F), 0 < ‖a‖ → ‖a‖ < 1 →
    ∀ (p : F[X]), p ≠ 0 → ∀ (n : ℕ) (ε : ℝ), ε < ‖p.leadingCoeff‖ * (‖a‖ ^ n) ^ p.natDegree →
      μ {x | ‖p.eval x‖ ≤ ε} ≤ (p.natDegree : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ n * μ (closedBall 0 1))

theorem polynomialSublevelMeasure : PolynomialSublevelMeasureStatement F := by
  classical
  intro μ _ a ha ha' p hp n ε hε
  obtain ⟨s, hs, hcover⟩ := polynomialSublevelCover p hp ε _ (pow_pos ha _) hε
  calc
    _ ≤ μ (⋃ y ∈ s, closedBall y (‖a‖ ^ n)) := measure_mono hcover
    _ ≤ ∑ y ∈ s, μ (closedBall y (‖a‖ ^ n)) := measure_biUnion_finset_le s _
    _ = (s.card : ℝ≥0∞) * μ (closedBall 0 (‖a‖ ^ n)) := by
      simp_rw [Measure.addHaar_closedBall_center, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hs) (measure_closedBall_pow_le μ a ha ha' n)

end Langlands.Analysis
