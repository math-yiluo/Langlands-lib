import Langlands.Global.GeneralLinearResidualConcentrationGram

/-! # Weighted mass sufficient for vanishing of the Gram tests -/
noncomputable section
open Filter MeasureTheory Langlands.Analysis
open scoped Topology ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

private theorem reflected_character_bound (s : Z) (u : Y) (τ : W) {T : ℝ} (ht : 1 ≤ T)
    (z : Z) (hz : ∀ i, (z i).re = (1 + T⁻¹) * (s i).re) :
    ‖heightShiftCharacter u (reflectedHeight z ∘ τ)‖ ≤ Real.exp (∑ i, 2 * ‖s‖ * |u i|) := by
  simp only [heightShiftCharacter, Complex.norm_exp, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Function.comp_apply, reflectedHeight, Complex.conj_re,
    neg_mul, Finset.sum_neg_distrib, neg_neg, Real.exp_le_exp]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  have ht' : 0 < T := by linarith
  rw [abs_mul, hz, abs_mul, abs_of_pos (by positivity : 0 < 1 + T⁻¹)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [inv_le_one_of_one_le₀ ht])
    ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm s _)) (abs_nonneg _) (by norm_num)) (abs_nonneg _)

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Total absolute mass weighted by the reciprocal of a power of the
scaled distance to the evaluation parameter. -/
def concentrationMass (x : D.Centre) (H : E → ℂ) (s : Z) (T : ℝ) (p : ℕ) : ℝ :=
  ∫ v, ‖H v‖ / (1 + ‖T • (D.planeParameter x v - s)‖) ^ p

theorem integrable_concentrationMass (x : D.Centre) {H : E → ℂ} (hi : Integrable H)
    (s : Z) (T : ℝ) (p : ℕ) :
    Integrable (fun v => ‖H v‖ / (1 + ‖T • (D.planeParameter x v - s)‖) ^ p) := by
  have hc : Continuous (fun v => (1 + ‖T • (D.planeParameter x v - s)‖) ^ p) :=
    by have hh := D.continuous_planeParameter x; fun_prop
  refine hi.norm.mono' (hi.norm.aestronglyMeasurable.div₀ hc.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

variable {s : Fin b → ℂ} {K B T : ℝ}

theorem gramTest_planeEntry_eventually (x : D.Centre) (τ : W) {H : E → ℂ} (hi : Integrable H)
    (ht : 1 ≤ T) (hx : ∀ v i, (D.planeParameter x v i).re = (1 + T⁻¹) * (s i).re)
    (hB : ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (p : ℕ) (u : Y) {ε : ℝ}
    (hm : D.concentrationMass x H s T p * ((3 ^ b * Real.exp B) ^ p * Real.exp B ^ p *
      Real.exp (∑ i, 2 * ‖s‖ * |u i|)) < ε) :
    ∀ᶠ n : ℕ in atTop, ‖gramTest (concentrationCoeffs s K p (T,n)) u (D.planeEntry x τ H)‖ < ε := by
  let z := D.planeParameter x
  let r := fun v => reflectedHeight (z v) ∘ τ
  let A := Real.exp (∑ i, 2 * ‖s‖ * |u i|)
  let F := fun n => heightConcentration (heightAverage (n + 1)) s T K
  let g := heightConcentration (dslope Complex.exp 0) s T K
  let M := fun (f : Z → ℂ) (v : E) => ‖H v‖ *
    (‖f (z v) ^ p‖ * ‖f (r v) ^ p‖ * ‖heightShiftCharacter u (r v)‖)
  have hr : Continuous r := continuous_pi fun i =>
    (Complex.continuous_conj.comp ((continuous_apply (τ i)).comp (D.continuous_planeParameter x))).neg
  have hu (v : E) : ‖heightShiftCharacter u (r v)‖ ≤ A :=
    reflected_character_bound s u τ ht (z v) (hx v)
  have h₁ (v : E) := Real.exp_le_exp.mpr (hB (z v) (hx v)).1
  have h₂ (v : E) := Real.exp_le_exp.mpr ((hB (z v) (hx v)).2 τ)
  have hf (a : Z) : Tendsto (fun n => F n a) atTop (𝓝 (g a)) :=
    (tendsto_heightConcentration s T K a).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n => ∫ v, M (F n) v) atTop (𝓝 (∫ v, M g v)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun v => ‖H v‖ * (Real.exp B ^ p * Real.exp B ^ p * A)) _ (hi.norm.mul_const _) _ _
    · intro n
      have hc : Continuous (fun a => F n a ^ p) := by
        let c := concentrationCoeffs s K p (T,n)
        rw [show (fun a => F n a ^ p) = heightTranslateSum c.support c from
          funext fun a => (concentrationCoeffs_eq s K p (T,n) a).symm]
        exact continuous_heightTranslateSum _ _
      have hch : Continuous (heightShiftCharacter u) := by unfold heightShiftCharacter; fun_prop
      exact hi.norm.aestronglyMeasurable.mul ((((hc.comp (D.continuous_planeParameter x)).norm.mul
        (hc.comp hr).norm).mul (hch.comp hr).norm).aestronglyMeasurable)
    · intro n
      filter_upwards with v
      unfold M
      rw [Real.norm_of_nonneg (by positivity), norm_pow, norm_pow]
      have ha : ‖F n (z v)‖ ≤ Real.exp B := (heightConcentration_le _ _ _ _ _).trans (h₁ v)
      have hb : ‖F n (r v)‖ ≤ Real.exp B := (heightConcentration_le _ _ _ _ _).trans (h₂ v)
      gcongr
      exact hu v
    · filter_upwards with v
      exact tendsto_const_nhds.mul ((((hf (z v)).pow p).norm.mul
        ((hf (r v)).pow p).norm).mul tendsto_const_nhds)
  have hlt : (∫ v, M g v) < ε := by
    refine lt_of_le_of_lt ?_ hm
    unfold concentrationMass
    rw [← integral_mul_const]
    apply integral_mono_of_nonneg (Eventually.of_forall fun v => by unfold M; positivity)
      ((D.integrable_concentrationMass x hi s T p).mul_const _)
    filter_upwards with v
    have ha : (1 + ‖T • (z v - s)‖) * ‖g (z v)‖ ≤ 3 ^ b * Real.exp B :=
      (heightConcentration_decay s T K _).trans (mul_le_mul_of_nonneg_left (h₁ v) (by positivity))
    have hb : ‖g (r v)‖ ≤ Real.exp B := le_of_tendsto (hf (r v)).norm
      (Eventually.of_forall fun _ => (heightConcentration_le _ _ _ _ _).trans (h₂ v))
    have ha' := pow_le_pow_left₀ (by positivity) ha p
    unfold M
    rw [norm_pow, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ = ‖H v‖ * (((1 + ‖T • (z v - s)‖) * ‖g (z v)‖) ^ p * ‖g (r v)‖ ^ p *
          ‖heightShiftCharacter u (r v)‖) := by unfold z; rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hu v
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  refine lt_of_le_of_lt (D.gramTest_planeEntry_le x τ hi _ _) ?_
  simpa only [concentrationCoeffs_eq, M, F, z, r] using hn

/-- The plane and the kernel may change with the outer scale. -/
theorem tendsto_gramTest_planeEntry (x : ℝ → D.Centre) (τ : W) (H : ℝ → E → ℂ)
    (hB : ∀ T : ℝ, 0 < T → ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (hi : ∀ T : ℝ, 1 ≤ T → Integrable (H T)) (p : ℕ)
    (hm : Tendsto (fun T => D.concentrationMass (x T) (H T) s T p) atTop (𝓝 0)) (u : Y) :
    Tendsto (fun a => gramTest (concentrationCoeffs s K p a) u (D.planeEntry (x a.1) τ (H a.1)))
      (atTop.curry atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_zero_right, eventually_curry_iff]
  have ht := hm.mul_const ((3 ^ b * Real.exp B) ^ p * Real.exp B ^ p *
    Real.exp (∑ i, 2 * ‖s‖ * |u i|))
  rw [zero_mul] at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds hε)] with T hT h
  exact D.gramTest_planeEntry_eventually (x T) τ (hi T hT) hT (hx T hT)
    (hB T (one_pos.trans_le hT)) p u h

theorem mem_concentrationGram_of_planeEntries {ι : Type*} [Fintype ι]
    (x : ℝ → D.Centre) (τ : ι → W) (H : ι → ℝ → E → ℂ)
    (hB : ∀ T : ℝ, 0 < T → ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (hi : ∀ i, ∀ T : ℝ, 1 ≤ T → Integrable (H i T)) (p : ℕ)
    (hm : ∀ i, Tendsto (fun T => D.concentrationMass (x T) (H i T) s T p) atTop (𝓝 0))
    {A : Y → Y → ℂ} (he : ∀ T : ℝ, 1 ≤ T → A = ∑ i, D.planeEntry (x T) (τ i) (H i T)) :
    A ∈ concentrationGram s K p := by
  rw [mem_concentrationGram]
  intro u
  have hh := tendsto_finsetSum Finset.univ fun i _ =>
    D.tendsto_gramTest_planeEntry x (τ i) (H i) hB hx (hi i) p (hm i) u
  rw [Finset.sum_const_zero] at hh
  apply hh.congr'
  rw [EventuallyEq, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  filter_upwards with n
  rw [he T hT]
  simp only [gramTest, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
