import Langlands.Stabilization.Local.SL2Spherical
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Differentiating the split scalar and evaluating the height-zero coefficients -/

noncomputable section
open Real Metric
namespace Langlands.Stabilization.Local.SL2Check

private theorem shells (z : ℂ) (h : ‖z‖ < 1) : shellSum z = scalar z := by
  have hz : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h)
  have he := (((hasSum_geometric_of_norm_lt_one h).mul_right z).mul_left (2 / 3 : ℂ)).tsum_eq
  simp only [shellSum, pow_succ, he, scalar]
  field_simp
  ring

private theorem scalar_ne {z : ℂ} (h1 : z ≠ 1) (h3 : z ≠ 3) : scalar z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h3.symm) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1.symm))

private def logFactor (z : ℂ) := 2 / ((1 - z) * (3 - z))

private theorem scalar_deriv {g : ℂ → ℂ} {d z : ℂ} (hg : HasDerivAt g d 1) (he : g 1 = z)
    (h1 : z ≠ 1) (h3 : z ≠ 3) :
    HasDerivAt (fun r => scalar (g r)) (d * logFactor z * scalar z) 1 := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  have hq : 3 - z ≠ 0 := sub_ne_zero.mpr h3.symm
  have h := (hg.const_sub 3).fun_div ((hg.const_sub 1).const_mul 3)
    (by simp only [he]; exact mul_ne_zero (by norm_num) hn)
  rw [he] at h
  convert h using 1
  · rfl
  unfold logFactor scalar
  field_simp
  ring

private theorem factor_deriv (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) (h3 : z ≠ 3)
    (h13 : 3 * z ≠ 1) :
    oppositeFamily z 1 = 1 ∧ HasDerivAt (oppositeFamily z) (2 * traceValue z) 1 := by
  have hi1 : z⁻¹ ≠ 1 := by simpa
  have hi3 : z⁻¹ ≠ 3 := fun e => h13 (by rw [← e, inv_mul_cancel₀ h0])
  have hc := scalar_ne h1 h3
  have hci := scalar_ne hi1 hi3
  constructor
  · simp [oppositeFamily, hc, hci]
  have hm : HasDerivAt (fun r : ℂ => z * r) z 1 := by
    simpa using (hasDerivAt_id' (1 : ℂ)).const_mul z
  have hm2 : HasDerivAt (fun r : ℂ => z * r ^ 2) (z * 2) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℂ)).pow 2).const_mul z
  have hmi : HasDerivAt (fun r : ℂ => (z * r)⁻¹) (-z / z ^ 2) 1 := by
    simpa only [mul_one] using! hm.inv (by simp [h0])
  have ha := scalar_deriv hm (by simp) h1 h3
  have hb := scalar_deriv hmi (by simp) hi1 hi3
  have hd := scalar_deriv hm2 (by simp) h1 h3
  have h := ((hasDerivAt_const (1 : ℂ) (scalar z * scalar z⁻¹)).fun_div (ha.fun_mul hb)
    (by simpa using mul_ne_zero hc hci)).fun_mul (hd.div_const (scalar z))
  simp only [one_pow, mul_one, zero_mul, zero_sub, div_self hc, div_self (mul_ne_zero hc hci),
    one_mul] at h
  convert h using 1
  · rfl
  calc
    2 * traceValue z = z * logFactor z - (-z / z ^ 2) * logFactor z⁻¹ := by
      have h1' := sub_ne_zero.mpr h1.symm
      have h3' := sub_ne_zero.mpr h3.symm
      have h13' := sub_ne_zero.mpr h13
      have h3z := sub_ne_zero.mpr h3
      unfold traceValue logFactor
      rw [show 3 - z⁻¹ = (3 * z - 1) / z by field_simp,
        show 1 - z⁻¹ = (z - 1) / z by field_simp]
      generalize he : 3 * z - 1 = b at h13' ⊢
      field_simp [h1, h3, h13']
      rw [← he]
      ring
    _ = _ := by
      generalize scalar z⁻¹ = b at hci ⊢
      generalize scalar z = a at hc ⊢
      field_simp [hc, hci, h0]
      ring

private theorem trace_diff {z : ℂ} (ha : z ≠ 3) (hb : 3 * z ≠ 1) :
    DifferentiableAt ℂ traceValue z := by
  unfold traceValue
  apply DifferentiableAt.div (by fun_prop) (by fun_prop)
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

private theorem avoids {z : ℂ} (h : ‖z‖ ≤ 1) : z ≠ 3 := by
  rintro rfl
  norm_num at h

private theorem unit_regular {z : ℂ} (h : ‖z‖ = 1) : 3 * z ≠ 1 := by
  intro he
  have := congrArg norm he
  norm_num [norm_mul, h] at this

theorem traceValue_mean_mul (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall 0 R)) :
    circleAverage (fun z => traceValue z * g z) 0 R = 0 := by
  have hd : DifferentiableOn ℂ traceValue (closedBall 0 R) := by
    intro z hz
    have h : ‖z‖ ≤ R := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    apply trace_diff (avoids (by linarith))
    intro he
    have := congrArg norm he
    norm_num [norm_mul] at this
    linarith
  have hc : DiffContOnCl ℂ (fun z => traceValue z * g z) (ball 0 |R|) := by
    rw [abs_of_pos hr]; exact (hd.mul hg).diffContOnCl_ball Set.Subset.rfl
  rw [hc.circleAverage]
  simp [traceValue]

private theorem small_mean (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3) :
    circleAverage traceValue 0 R = 0 := by
  simpa using traceValue_mean_mul R hr hR (fun _ => 1) (by fun_prop)

theorem inverse_trace (z : ℂ) : traceValue z⁻¹ = traceValue z := by
  by_cases h : z = 0
  · simp [h]
  have he : (z⁻¹ - 3) * (3 * z⁻¹ - 1) = (z - 3) * (3 * z - 1) / z ^ 2 := by
    field_simp; ring
  unfold traceValue
  rw [he, div_div_eq_mul_div]
  congr 1
  field_simp

private theorem large_mean (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3) :
    circleAverage traceValue 0 R⁻¹ = 0 := by
  refine Eq.trans ?_ (small_mean R hr hR)
  rw [circleAverage_eq_circleAverage_zero_one,
    circleAverage_eq_circleAverage_zero_one (R := R), ← circleAverage_zero_one_congr_inv
      (f := fun z => traceValue (↑R * z + 0))]
  congr 1
  funext z
  simp only [add_zero, Complex.ofReal_inv]
  rw [← inverse_trace ((R : ℂ) * z⁻¹), mul_inv, inv_inv]

private def part (z : ℂ) := -(1 / 4 : ℂ) - z / (2 * (3 - z))

private theorem part_diff {z : ℂ} (h : ‖z‖ ≤ 1) : DifferentiableAt ℂ part z := by
  unfold part
  apply DifferentiableAt.sub (by fun_prop)
  apply DifferentiableAt.div (by fun_prop) (by fun_prop)
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (avoids h).symm)

private theorem unit_split (z : ℂ) (h : ‖z‖ = 1) : traceValue z = part z + part z⁻¹ := by
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [h]; norm_num)
  have ha := sub_ne_zero.mpr (avoids h.le)
  have hb := sub_ne_zero.mpr (unit_regular h)
  have hc := sub_ne_zero.mpr (avoids h.le).symm
  unfold traceValue part
  rw [show 3 - z⁻¹ = (3 * z - 1) / z by field_simp]
  generalize he : 3 * z - 1 = b at hb ⊢
  field_simp [ha, hb, hc, hn]
  rw [← he]
  ring

private theorem unit_mean : circleAverage traceValue 0 1 = -(1 / 2 : ℂ) := by
  have hd : DifferentiableOn ℂ part (closedBall 0 1) :=
    fun _ hz => (part_diff (by simpa using hz)).differentiableWithinAt
  have hm : circleAverage part 0 1 = part 0 :=
    DiffContOnCl.circleAverage (by rw [abs_one]; exact hd.diffContOnCl_ball Set.Subset.rfl)
  have h1 : CircleIntegrable part 0 1 := (hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable
    (by norm_num)
  have h2 : CircleIntegrable (fun z => part z⁻¹) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    intro z hz
    have he : ‖z‖ = 1 := by simpa using hz
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    exact ((part_diff (show ‖z⁻¹‖ ≤ 1 by simp [he])).continuousAt.comp (continuousAt_inv₀ hn)).continuousWithinAt
  refine Eq.trans (circleAverage_congr_sphere (f₂ := fun z => part z + part z⁻¹) ?_) ?_
  · intro z hz
    exact unit_split z (by simpa using hz)
  rw [circleAverage_fun_add h1 h2, circleAverage_zero_one_congr_inv, hm]
  norm_num [part]

theorem sphericalStatement : SphericalStatement := by
  refine ⟨shells, factor_deriv, fun _ h => trace_diff (avoids h.le) (unit_regular h), unit_mean, ?_⟩
  intro R hr hR
  have hs := small_mean R hr hR
  have hl := large_mean R hr hR
  refine ⟨hs, hl, fun a => ?_⟩
  have he : normalizedTrace = fun _ => (0 : ℂ) := by funext; simp [normalizedTrace]
  simp [compactCoefficient, hs, hl, he, circleAverage_const]

end Langlands.Stabilization.Local.SL2Check
