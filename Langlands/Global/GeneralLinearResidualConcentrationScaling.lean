import Langlands.Global.GeneralLinearResidualConcentrationMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scaling the concentration mass on vertical planes -/
noncomputable section
open Filter MeasureTheory Module
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "Z" => (Fin b → ℂ)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

/-- Polynomial growth in the parameter with an additional power loss in
the dilation scale. The bounding constant is independent of both variables. -/
def HasScaledPlaneGrowth (x : ℝ → D.Centre) (H : ℝ → E → ℂ) (q N : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ v,
    ‖H T v‖ ≤ A * T ^ q * (1 + ‖D.planeParameter (x T) v‖) ^ N

theorem exists_imaginary_norm_bound (s : Z) (y : D.Centre)
    (hy : ∀ i, (s i).im = y.val (D.slots i).1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : D.Centre) (v : E) (T : ℝ),
      1 + ‖T • (v - eD y)‖ ≤ C * (1 + ‖T • (D.planeParameter x v - s)‖) := by
  let e := (eD).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨1 + ‖e‖, by positivity, fun x v T => ?_⟩
  have h : ‖T • ((eD).symm v - y)‖ ≤ ‖T • (D.planeParameter x v - s)‖ := by
    change ‖(T • ((eD).symm v - y)).val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    let i := D.slots.symm ⟨j, ⟨0, D.hm j⟩⟩
    have he : (D.slots i).1 = j := by simp [i]
    have hm : (T • ((eD).symm v - y)).val j = (T • (D.planeParameter x v - s) i).im := by
      simp [planeParameter, intervalArray, Complex.real_smul, hy, he]
    rw [hm, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm (T • (D.planeParameter x v - s)) i)
  have heq : T • (v - eD y) = e (T • ((eD).symm v - y)) := by
    change _ = eD _
    rw [map_smul, map_sub, LinearEquiv.apply_symm_apply]
  rw [heq]
  refine (add_le_add_right ((e.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg e))) 1).trans ?_
  nlinarith [norm_nonneg e, norm_nonneg (T • (D.planeParameter x v - s))]

private theorem scaled_majorant {A C T r t u w : ℝ} {q N p : ℕ}
    (ha : 0 ≤ A) (_hc : 0 ≤ C) (ht : 0 < T) (hr : 0 < r) (ht' : 0 < t)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (htc : t ≤ C * r) {a : ℝ}
    (h : a ≤ A * T ^ q * u ^ N) (huw : u ≤ w * r) :
    a / r ^ (p + N) ≤ (A * w ^ N * C ^ p) * T ^ q * (t ^ p)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ A * T ^ q * (w * r) ^ N * (C * r) ^ p := by
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      gcongr
    _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring

private theorem one_add_norm_shift (z s : Z) {T : ℝ} (ht : 1 ≤ T) :
    1 + ‖z‖ ≤ (1 + ‖s‖) * (1 + ‖T • (z - s)‖) := by
  have ht' : 0 ≤ T := by linarith
  rw [norm_smul, Real.norm_of_nonneg ht']
  have h := le_mul_of_one_le_left (norm_nonneg (z - s)) ht
  nlinarith [norm_le_norm_sub_add z s, mul_nonneg (norm_nonneg s) (mul_nonneg ht' (norm_nonneg (z - s)))]

theorem finrank_plane : finrank ℝ E = D.k - 1 :=
  (eD).finrank_eq.symm.trans (finrank_intervalCentreSpace D.m D.d D.hk D.hm D.hd)

theorem tendsto_concentrationMass (s : Z) (y : D.Centre)
    (hy : ∀ i, (s i).im = y.val (D.slots i).1) (x : ℝ → D.Centre) (H : ℝ → E → ℂ)
    {q N : ℕ} (hH : D.HasScaledPlaneGrowth x H q N) (hq : q < D.k - 1) :
    Tendsto (fun T => D.concentrationMass (x T) (H T) s T (D.k + N)) atTop (𝓝 0) := by
  obtain ⟨C, hc, hC⟩ := D.exists_imaginary_norm_bound s y hy
  obtain ⟨A, ha, hA⟩ := hH
  let M := A * (1 + ‖s‖) ^ N * C ^ D.k
  let f := fun w : E => ((1 + ‖w‖) ^ D.k)⁻¹
  have hp : (finrank ℝ E : ℝ) < D.k := by
    rw [D.finrank_plane]
    exact_mod_cast Nat.sub_lt D.hk (by decide : 0 < 1)
  have hf : Integrable f := by
    simpa only [f, fun w : E => Real.rpow_neg (by positivity : 0 ≤ 1 + ‖w‖) (D.k : ℝ), Real.rpow_natCast] using
      (integrable_one_add_norm (μ := volume (α := E)) hp)
  have hlim : Tendsto (fun T : ℝ => (M * ∫ w, f w) * (T ^ (D.k - 1 - q))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using ((tendsto_pow_atTop (α := ℝ) (by omega : D.k - 1 - q ≠ 0)).inv_tendsto_atTop.const_mul
      (M * ∫ w, f w))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun T => integral_nonneg fun _ => by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
  have ht' : 0 < T := one_pos.trans_le ht
  let v₀ := eD y
  calc
    _ ≤ ∫ v, M * T ^ q * f (T • (v + -v₀)) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun v => by positivity)
        (((hf.comp_smul ht'.ne').comp_add_right (-v₀)).const_mul _)
      filter_upwards with v
      rw [← sub_eq_add_neg]
      exact scaled_majorant ha hc ht' (by positivity) (by positivity) (by positivity) (by positivity)
        (hC (x T) v T) (hA T ht v) (one_add_norm_shift _ _ ht)
    _ = _ := by
      rw [integral_const_mul, integral_add_right_eq_self (fun v => f (T • v)),
        Measure.integral_comp_smul_of_nonneg volume f T (hR := ht'.le), smul_eq_mul, D.finrank_plane,
        show T ^ (D.k - 1) = T ^ q * T ^ (D.k - 1 - q) by rw [← pow_add, Nat.add_sub_of_le hq.le]]
      field_simp

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
