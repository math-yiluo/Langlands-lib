import Langlands.Global.GeneralLinearResidualPairedScale

/-! # The product of source and target concentration tests -/
noncomputable section
open Filter MeasureTheory Langlands.Analysis
open scoped Topology ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Z" => (Fin b → ℂ)
local notation "Y" => (Fin b → ℝ)
local notation "W" => Equiv.Perm (Fin b)

/-- The factor multiplying a kernel after a quadratic concentration test,
with the fixed height translate absorbed into the kernel. -/
def pairedProbe (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ) (τ : W) (z : Z) : ℂ :=
  let F := heightConcentration (heightAverage (a.2 + 1)) s a.1 K
  F z ^ p * conj (F (reflectedHeight z ∘ τ) ^ p)

theorem continuous_pairedProbe (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ) (τ : W) :
    Continuous (pairedProbe s K p a τ) := by
  have hc : Continuous (fun z => heightConcentration (heightAverage (a.2 + 1)) s a.1 K z ^ p) := by
    let c := concentrationCoeffs s K p a
    rw [show (fun z => heightConcentration (heightAverage (a.2 + 1)) s a.1 K z ^ p) =
      heightTranslateSum c.support c from funext fun z => (concentrationCoeffs_eq s K p a z).symm]
    exact continuous_heightTranslateSum _ _
  exact hc.mul (Complex.continuous_conj.comp (hc.comp (continuous_reflected_comp τ)))

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Keep the complex phase of the Gram integral for subsequent regrouping. -/
theorem conj_gramTest_planeEntry (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ)
    (x : D.Centre) (τ : W) {H : E → ℂ} (hi : Integrable H) (u : Y) :
    conj (gramTest (concentrationCoeffs s K p a) u (D.planeEntry x τ H)) =
      ∫ v, H v * weylHeightTest τ 0 u (D.planeParameter x v) *
        pairedProbe s K p a τ (D.planeParameter x v) := by
  let c := concentrationCoeffs s K p a
  let f (y t : Y) (v : E) := c y * (conj (c t) * (H v *
    weylHeightTest τ y (t + u) (D.planeParameter x v)))
  have hf (y t : Y) : Integrable (f y t) := by
    have hc := (weylHeightTest_differentiable τ y (t + u)).continuous.comp (D.continuous_planeParameter x)
    have h := hi.mul_bdd (c := ‖weylHeightTest τ y (t + u) (D.planeParameter x 0)‖)
      hc.aestronglyMeasurable (Eventually.of_forall fun v => (norm_weylHeightTest_eq τ y (t + u)
        (fun i => by simp [planeParameter, intervalArray])).le)
    exact (h.const_mul _).const_mul _
  have he : gramTest c u (D.planeEntry x τ H) =
      conj (∫ v, ∑ y ∈ c.support, ∑ t ∈ c.support, f y t v) := by
    rw [gramTest, integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun t _ => hf y t), map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ (fun t _ => hf y t)]
    simp only [planeEntry, f, integral_const_mul, map_sum, map_mul, starRingEnd_self_apply]
  rw [he, starRingEnd_self_apply]
  apply integral_congr_ae
  filter_upwards with v
  let z := D.planeParameter x v
  have h0 : heightShiftCharacter (0 : Y) z = 1 := by simp [heightShiftCharacter]
  apply (starRingEnd ℂ).injective
  change conj (∑ y ∈ c.support, ∑ t ∈ c.support, f y t v) =
    conj (H v * weylHeightTest τ 0 u z * pairedProbe s K p a τ z)
  have hc (w : Z) : heightConcentration (heightAverage (a.2 + 1)) s a.1 K w ^ p =
      heightTranslateSum c.support c w := (concentrationCoeffs_eq s K p a w).symm
  simp only [pairedProbe, hc, f, heightTranslateSum, map_sum, map_mul, starRingEnd_self_apply,
    weylHeightTest_conj, heightShiftCharacter_add, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum,
    reflectedHeight, Function.comp_def, h0, map_one, one_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold z; ring

variable {s : Fin b → ℂ} {K B T : ℝ}

private theorem probe_eventually (x : ℝ → D.Centre) (τ : W) (H : ℝ → E → ℂ) (hi : Integrable (H T))
    (hx : ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (hB : ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (p m : ℕ) {ε : ℝ} (hm : D.concentrationMass (x T) (D.pairedKernel x H s τ m T) s T p *
      ((3 ^ b * Real.exp B) * (3 ^ b * Real.exp B)) ^ (p + m) < ε) :
    ∀ᶠ n : ℕ in atTop, ‖∫ v, H T v * pairedProbe s K (p+m) (T,n) τ (D.planeParameter (x T) v)‖ < ε := by
  let z := D.planeParameter (x T)
  let r := fun v => reflectedHeight (z v) ∘ τ
  let F := fun n => heightConcentration (heightAverage (n + 1)) s T K
  let g := heightConcentration (dslope Complex.exp 0) s T K
  let G := fun v => H T v * (g (z v) ^ (p+m) * conj (g (r v) ^ (p+m)))
  have h₁ (v : E) := Real.exp_le_exp.mpr (hB (z v) (hx v)).1
  have h₂ (v : E) := Real.exp_le_exp.mpr ((hB (z v) (hx v)).2 τ)
  have hf (a : Z) : Tendsto (fun n => F n a) atTop (𝓝 (g a)) :=
    (tendsto_heightConcentration s T K a).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => ∫ v, H T v * pairedProbe s K (p+m) (T,n) τ (z v))
      atTop (𝓝 (∫ v, G v)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun v => ‖H T v‖ * (Real.exp B ^ (p+m) * Real.exp B ^ (p+m))) _ (hi.norm.mul_const _) _ _
    · intro n
      exact hi.aestronglyMeasurable.mul (((continuous_pairedProbe s K (p+m) (T,n) τ).comp
        (D.continuous_planeParameter (x T))).aestronglyMeasurable)
    · intro n
      filter_upwards with v
      change ‖H T v * (F n (z v) ^ (p+m) * conj (F n (r v) ^ (p+m)))‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow]
      have ha : ‖F n (z v)‖ ≤ Real.exp B := (heightConcentration_le _ _ _ _ _).trans (h₁ v)
      have hb : ‖F n (r v)‖ ≤ Real.exp B := (heightConcentration_le _ _ _ _ _).trans (h₂ v)
      gcongr
    · filter_upwards with v
      exact tendsto_const_nhds.mul (((hf (z v)).pow (p+m)).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp ((hf (r v)).pow (p+m))))
  suffices hlt : ‖∫ v, G v‖ < ε from hlim.norm.eventually (gt_mem_nhds hlt)
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) hm
  unfold concentrationMass
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((D.integrable_concentrationMass (x T) (D.integrable_pairedKernel x s τ m hi) s T p).mul_const _)
  filter_upwards with v
  let a := 1 + ‖T • (z v - s)‖
  let c := 1 + ‖T • (r v - s)‖
  let M := 3 ^ b * Real.exp B
  have ha : a * ‖g (z v)‖ ≤ M :=
    (heightConcentration_decay s T K _).trans (mul_le_mul_of_nonneg_left (h₁ v) (by positivity))
  have hb : c * ‖g (r v)‖ ≤ M :=
    (heightConcentration_decay s T K _).trans (mul_le_mul_of_nonneg_left (h₂ v) (by positivity))
  have ha' : 0 < a := by unfold a; positivity
  have hc : 1 ≤ c := le_add_of_nonneg_right (norm_nonneg _)
  rw [norm_pairedKernel]
  change ‖H T v * (g (z v) ^ (p+m) * conj (g (r v) ^ (p+m)))‖ ≤
    ‖H T v‖ / (a * c) ^ m / a ^ p * (M * M) ^ (p+m)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow, div_div,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖H T v‖ * (‖g (z v)‖ ^ (p+m) * ‖g (r v)‖ ^ (p+m)) * ((a*c) ^ m * (a*c) ^ p) := by
      gcongr
      exact le_mul_of_one_le_right ha'.le hc
    _ = ‖H T v‖ * ((a * ‖g (z v)‖) * (c * ‖g (r v)‖)) ^ (p+m) := by
      rw [← pow_add, Nat.add_comm m p, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

theorem tendsto_pairedProbe (s : Z) (y : D.Centre) (hy : ∀ i, (s i).im = y.val (D.slots i).1)
    (x : ℝ → D.Centre) (τ : W) (H : ℝ → E → ℂ)
    (hB : ∀ T : ℝ, 0 < T → ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
      scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B)
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ v i, (D.planeParameter (x T) v i).re = (1 + T⁻¹) * (s i).re)
    (hi : ∀ T : ℝ, 1 ≤ T → Integrable (H T)) {q N m : ℕ} (hg : D.HasScaledPlaneGrowth x H q N)
    (hl : reflectedHeight s ∘ τ = s → D.HasLocalPlaneBound x H s q m) (hq : q - m < D.k - 1) :
    Tendsto (fun a : ℝ × ℕ => ∫ v, H a.1 v * pairedProbe s K (D.k + N + m) a τ
      (D.planeParameter (x a.1) v)) (atTop.curry atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_zero_right, eventually_curry_iff]
  have hm := D.tendsto_concentrationMass s y hy x _ (hg.paired hl) hq
  have ht := hm.mul_const (((3 ^ b * Real.exp B) * (3 ^ b * Real.exp B)) ^ (D.k + N + m))
  rw [zero_mul] at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds hε)] with T hT h
  exact D.probe_eventually x τ H (hi T hT) (hx T hT) (hB T (one_pos.trans_le hT)) (D.k + N) m h

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
