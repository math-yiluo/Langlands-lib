import Langlands.Global.GeneralLinearResidualConcentrationScaling
import Mathlib.MeasureTheory.Integral.Pi

/-! # Integrable majorants for independent simple pole factors -/
noncomputable section
open MeasureTheory
open scoped NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual

/-- A sum of dilations of a fixed integrable kernel. -/
def dyadicMajorant (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), 8 * (2 : ℝ) ^ j * ((1 + ‖((2 : ℝ) ^ j) • x‖) ^ 2)⁻¹

namespace dyadicMajorant
variable {n : ℕ} {x r : ℝ}

theorem nonneg (n : ℕ) (x : ℝ) : 0 ≤ dyadicMajorant n x := by
  unfold dyadicMajorant
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem term_le (x : ℝ) {j : ℕ} (hj : j ≤ n) :
    8 * 2 ^ j / (1 + 2 ^ j * |x|) ^ 2 ≤ dyadicMajorant n x := by
  unfold dyadicMajorant
  have h := Finset.single_le_sum (f := fun l => 8 * (2 : ℝ) ^ l * ((1 + ‖((2 : ℝ) ^ l) • x‖) ^ 2)⁻¹)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rwa [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ j), Real.norm_eq_abs,
    ← div_eq_mul_inv] at h

theorem base (n : ℕ) (x : ℝ) : 1 ≤ dyadicMajorant n x * (1 + |x|) ^ 2 := by
  have h := term_le x (Nat.zero_le n)
  rw [pow_zero, mul_one, one_mul, div_le_iff₀ (by positivity)] at h
  exact le_trans (by norm_num) h

theorem pole (hr : ((2 : ℝ) ^ n)⁻¹ ≤ r) (hx : |x| ≤ r) :
    1 ≤ dyadicMajorant n x * (1 + |x|) ^ 2 * r := by
  have hr' : 0 ≤ r := (abs_nonneg x).trans hx
  by_cases hl : 1 ≤ r
  · exact (base n x).trans (le_mul_of_one_le_right (by have := nonneg n x; positivity) hl)
  let I := (Finset.range (n + 1)).filter fun j => (2 : ℝ) ^ j * r ≤ 1
  have hI : I.Nonempty := ⟨0, by simp [I, le_of_not_ge hl]⟩
  let j := I.max' hI
  have hj := Finset.mem_filter.mp (I.max'_mem hI)
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj.1)
  have he : 1 ≤ 2 * 2 ^ j * r := by
    rcases hjn.eq_or_lt with h|h
    · rw [h, mul_assoc]
      have hg := (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hr
      linarith
    · by_contra! h'
      have hj' : j + 1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [pow_succ']; exact h'.le⟩
      exact Nat.not_succ_le_self _ (I.le_max' _ hj')
  have hsmall : 2 ^ j * |x| ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) hj.2
  have he' : 1 ≤ 8 * 2 ^ j / (1 + 2 ^ j * |x|) ^ 2 * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (show 1 + 2 ^ j * |x| ≤ 2 by linarith) 2
    linarith
  apply he'.trans
  exact mul_le_mul_of_nonneg_right ((term_le x hjn).trans
    (le_mul_of_one_le_right (nonneg n x) (one_le_pow₀ (by simp)))) hr'

private def seed (x : ℝ) := ((1 + ‖x‖) ^ 2)⁻¹

private theorem integrable_seed : Integrable seed := by
  unfold seed
  simpa only [fun x : ℝ => Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖) ((2 : ℕ) : ℝ),
    Real.rpow_natCast] using (integrable_one_add_norm (μ := volume (α := ℝ))
      (by simp : (Module.finrank ℝ ℝ : ℝ) < ((2 : ℕ) : ℝ)))

private theorem integrable_term (j : ℕ) :
    Integrable (fun x : ℝ => 8 * (2 : ℝ) ^ j * seed (((2 : ℝ) ^ j) • x)) :=
  (integrable_seed.comp_smul (by positivity : (2 : ℝ) ^ j ≠ 0)).const_mul _

theorem integrable (n : ℕ) : Integrable (dyadicMajorant n) :=
  integrable_finsetSum _ fun j _ => integrable_term j

private theorem mass (n : ℕ) : (∫ x, dyadicMajorant n x) = ((n : ℝ) + 1) * (8 * ∫ x, seed x) := by
  unfold dyadicMajorant
  change (∫ x : ℝ, ∑ j ∈ Finset.range (n + 1), 8 * (2 : ℝ) ^ j * seed (((2 : ℝ) ^ j) • x)) = _
  rw [integral_finsetSum _ (fun j _ => integrable_term j)]
  have h (j : ℕ) : (∫ x : ℝ, 8 * (2 : ℝ) ^ j * seed (((2 : ℝ) ^ j) • x)) = 8 * ∫ x, seed x := by
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume seed _ (hR := by positivity),
      Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc, mul_assoc 8, mul_inv_cancel₀ (by positivity), mul_one]
  change (∑ j ∈ Finset.range (n + 1), ∫ x : ℝ, 8 * (2 : ℝ) ^ j * seed (((2 : ℝ) ^ j) • x)) = _
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {ι : Type*} [Fintype ι]

theorem product_bound (e : E ≃L[ℝ] (ι → ℝ)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
    Integrable (fun x => ∏ i, dyadicMajorant n (e x i)) ∧
    (∫ x, ∏ i, dyadicMajorant n (e x i)) ≤ B * (n : ℝ) ^ Fintype.card ι := by
  let m := e.toHomeomorph.toMeasurableEquiv
  let μ := Measure.map e volume
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  obtain ⟨c,hμ⟩ : ∃ c : ℝ≥0, μ = c • volume := ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  let A := 8 * ∫ x, seed x
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (integral_nonneg fun x => by unfold seed; positivity)
  refine ⟨(c : ℝ) * (2 * A) ^ Fintype.card ι, by positivity, fun n hn => ?_⟩
  let f := fun x : ι → ℝ => ∏ i, dyadicMajorant n (x i)
  have hi : Integrable f := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun _ : ι => dyadicMajorant n) (fun _ => integrable n)
  constructor
  · apply (integrable_map_equiv m f).mp
    change Integrable f μ
    rw [hμ]
    exact hi.smul_measure_nnreal
  · change (∫ x, f (m x)) ≤ _
    rw [← integral_map_equiv m f]
    change (∫ x, f x ∂μ) ≤ _
    rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    unfold f
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) (fun _ => dyadicMajorant n)]
    simp only [mass, Finset.prod_const, Finset.card_univ]
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by change 0 ≤ ((n : ℝ) + 1) * A; positivity)
    change ((n : ℝ) + 1) * A ≤ 2 * A * n
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by exact_mod_cast hn) ha]

end dyadicMajorant
end Langlands.Global.GeneralLinearResidual
