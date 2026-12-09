import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Normalized powers of a peak

Powers of a scalar peak with compact superlevel set give normalized averages of a
Banach-valued family. The averages converge uniformly when the family has a common
local bound at the peak and an integrable weighted envelope.
-/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

namespace Langlands.Archimedean

/-- A fixed power with integrable mass and weighted envelope suffices for
uniform convergence of all subsequent normalized power averages. -/
def NormalizedPowerLocalizationStatement : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (p : X → ℝ) (x₀ : X) (F : ι → X → E) (w : E) (W : X → ℝ) (N : ℕ),
    Continuous p → (∀ x, p x ∈ Icc 0 1) → p x₀ = 1 →
    (∀ x, p x = 1 → x = x₀) → IsCompact {x | (1 / 2 : ℝ) ≤ p x} →
    (∀ a, AEStronglyMeasurable (F a) μ) → (∀ x, 0 ≤ W x) →
    (∀ a x, ‖F a x - w‖ ≤ W x) →
    (∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ a, ‖F a x - w‖ ≤ ε) →
    Integrable (fun x => p x ^ N) μ → Integrable (fun x => p x ^ N * W x) μ →
    (∀ n : ℕ, 0 < ∫ x, p x ^ (N + n) ∂μ) ∧
    (∀ (n : ℕ) a, Integrable (fun x => p x ^ (N + n) • F a x) μ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a,
      ‖(∫ x, p x ^ (N + n) ∂μ)⁻¹ • (∫ x, p x ^ (N + n) • F a x ∂μ) - w‖ < ε

private theorem peak_gap {X : Type*} [TopologicalSpace X] {p : X → ℝ} {x₀ : X}
    (hp : Continuous p) (hrange : ∀ x, p x ∈ Icc 0 1)
    (hunique : ∀ x, p x = 1 → x = x₀) (hcompact : IsCompact {x | (1 / 2 : ℝ) ≤ p x})
    {U : Set X} (hU : IsOpen U) (hx₀U : x₀ ∈ U) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∉ U, p x ≤ r := by
  let C := {x | (1 / 2 : ℝ) ≤ p x} ∩ Uᶜ
  have hC : IsCompact C := hcompact.inter_right hU.isClosed_compl
  rcases eq_empty_or_nonempty C with hempty | hnonempty
  · refine ⟨1 / 2, by norm_num, by norm_num, fun x hx => le_of_not_ge ?_⟩
    intro hlarge
    have hxC : x ∈ C := ⟨hlarge, hx⟩
    simp [hempty] at hxC
  · obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hnonempty hp.continuousOn
    have hypos : (1 / 2 : ℝ) ≤ p y := hy.1
    have hylt : p y < 1 := lt_of_le_of_ne (hrange y).2 fun hyone =>
      hy.2 (hunique y hyone ▸ hx₀U)
    refine ⟨p y, (hrange y).1, hylt, fun x hx => ?_⟩
    by_cases hlarge : (1 / 2 : ℝ) ≤ p x
    · exact hmax ⟨hlarge, hx⟩
    · exact (le_of_not_ge hlarge).trans hypos

theorem normalizedPowerLocalization : NormalizedPowerLocalizationStatement := by
  intro X _ _ _ μ _ _ E _ _ _ ι p x₀ F w W N hp hrange hpeak hunique hcompact
    hmeas hW hbound hlocal hbase henvelope
  let mass (n : ℕ) := ∫ x, p x ^ (N + n) ∂μ
  let A := ∫ x, p x ^ N * W x ∂μ
  have hpow_le (n : ℕ) (x : X) : p x ^ (N + n) ≤ p x ^ N := by
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (hrange x).1 _) (pow_le_one₀ (hrange x).1 (hrange x).2)
  have hpow_meas (n : ℕ) : AEStronglyMeasurable (fun x => p x ^ (N + n)) μ :=
    (hp.pow _).measurable.aestronglyMeasurable
  have hpow_int (n : ℕ) : Integrable (fun x => p x ^ (N + n)) μ :=
    hbase.mono' (hpow_meas n) <| Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hrange x).1 _)]
      exact hpow_le n x
  have hmass_lower {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
      ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, b * s ^ (N + n) ≤ mass n := by
    obtain ⟨O, hx₀O, hO, hOfin⟩ := μ.exists_isOpen_measure_lt_top x₀
    let B := O ∩ {x | s < p x}
    have hB : IsOpen B := hO.inter (isOpen_lt continuous_const hp)
    have hx₀B : x₀ ∈ B := ⟨hx₀O, by simpa only [mem_ofPred_eq, hpeak] using hs₁⟩
    have hBfin : μ B < ⊤ := (measure_mono inter_subset_left).trans_lt hOfin
    refine ⟨μ.real B, ENNReal.toReal_pos (hB.measure_pos μ ⟨x₀, hx₀B⟩).ne' hBfin.ne, fun n => ?_⟩
    have hIndicator : Integrable (B.indicator (fun _ => s ^ (N + n))) μ :=
      (integrableOn_const hBfin.ne).integrable_indicator hB.measurableSet
    have hle (x : X) : B.indicator (fun _ => s ^ (N + n)) x ≤ p x ^ (N + n) := by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ hs₀.le hx.2.le _
      · rw [indicator_of_notMem hx]
        exact pow_nonneg (hrange x).1 _
    simpa only [mass, integral_indicator_const _ hB.measurableSet, smul_eq_mul] using
      integral_mono hIndicator (hpow_int n) hle
  have hmass_pos (n : ℕ) : 0 < mass n := by
    obtain ⟨b, hb, hlower⟩ := hmass_lower (s := 1 / 2) (by norm_num) (by norm_num)
    exact (mul_pos hb (by positivity)).trans_le (hlower n)
  have hcentered (n : ℕ) (a : ι) :
      Integrable (fun x => p x ^ (N + n) • (F a x - w)) μ := by
    apply henvelope.mono' ((hpow_meas n).smul ((hmeas a).sub aestronglyMeasurable_const))
    exact Eventually.of_forall fun x => by
      change ‖p x ^ (N + n) • (F a x - w)‖ ≤ p x ^ N * W x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hrange x).1 _)]
      exact mul_le_mul (hpow_le n x) (hbound a x) (norm_nonneg _) (pow_nonneg (hrange x).1 _)
  have hF_int (n : ℕ) (a : ι) : Integrable (fun x => p x ^ (N + n) • F a x) μ := by
    simpa only [Pi.add_def, ← smul_add, sub_add_cancel] using
      (hcentered n a).add ((hpow_int n).smul_const w)
  refine ⟨hmass_pos, hF_int, fun ε hε => ?_⟩
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨U, hU, hx₀U, hUbound⟩ := hlocal (ε / 2) hεhalf
  obtain ⟨r, hr₀, hr₁, hr⟩ := peak_gap hp hrange hunique hcompact hU hx₀U
  obtain ⟨s, hrs, hs₁⟩ := exists_between hr₁
  have hs₀ : 0 < s := hr₀.trans_lt hrs
  obtain ⟨b, hb, hlower⟩ := hmass_lower hs₀ hs₁
  have hlimit : Tendsto (fun n : ℕ => (r / s) ^ n * A) atTop (𝓝 0) := by
    have hdecay := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₀ hs₀.le)
      ((div_lt_one hs₀).2 hrs)
    simpa only [zero_mul] using hdecay.mul (tendsto_const_nhds (x := A))
  filter_upwards [(tendsto_order.1 hlimit).2 _ (mul_pos hεhalf (mul_pos hb (pow_pos hs₀ N)))]
    with n hn
  intro a
  have htail : r ^ n * A < (ε / 2) * (b * s ^ (N + n)) := calc
    r ^ n * A = s ^ n * ((r / s) ^ n * A) := by
      rw [div_pow]
      field_simp [hs₀.ne']
    _ < s ^ n * ((ε / 2) * (b * s ^ N)) := mul_lt_mul_of_pos_left hn (pow_pos hs₀ _)
    _ = (ε / 2) * (b * s ^ (N + n)) := by rw [pow_add]; ring
  have hpt (x : X) : ‖p x ^ (N + n) • (F a x - w)‖ ≤
      (ε / 2) * p x ^ (N + n) + r ^ n * (p x ^ N * W x) := by
    have hp₀ : 0 ≤ p x ^ (N + n) := pow_nonneg (hrange x).1 _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp₀]
    by_cases hx : x ∈ U
    · calc
        p x ^ (N + n) * ‖F a x - w‖ ≤ p x ^ (N + n) * (ε / 2) :=
          mul_le_mul_of_nonneg_left (hUbound x hx a) hp₀
        _ ≤ _ := by
          rw [mul_comm (p x ^ (N + n))]
          exact le_add_of_nonneg_right
            (mul_nonneg (pow_nonneg hr₀ _) (mul_nonneg (pow_nonneg (hrange x).1 _) (hW x)))
    · calc
        p x ^ (N + n) * ‖F a x - w‖ ≤ p x ^ (N + n) * W x :=
          mul_le_mul_of_nonneg_left (hbound a x) hp₀
        _ = p x ^ n * (p x ^ N * W x) := by rw [pow_add]; ring
        _ ≤ r ^ n * (p x ^ N * W x) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hrange x).1 (hr x hx) _)
            (mul_nonneg (pow_nonneg (hrange x).1 _) (hW x))
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hεhalf.le hp₀)
  have hleft := (hpow_int n).const_mul (ε / 2)
  have hright := henvelope.const_mul (r ^ n)
  have herror : ‖∫ x, p x ^ (N + n) • (F a x - w) ∂μ‖ ≤
      (ε / 2) * mass n + r ^ n * A := by
    simpa only [integral_add' hleft hright, integral_const_mul, mass, A] using
      norm_integral_le_of_norm_le (hleft.add hright) (Eventually.of_forall hpt)
  have hcenter_identity : (∫ x, p x ^ (N + n) • (F a x - w) ∂μ) =
      (∫ x, p x ^ (N + n) • F a x ∂μ) - mass n • w := by
    simp only [smul_sub]
    rw [integral_sub (hF_int n a) ((hpow_int n).smul_const w), integral_smul_const]
  have hdifference : (mass n)⁻¹ • (∫ x, p x ^ (N + n) • F a x ∂μ) - w =
      (mass n)⁻¹ • (∫ x, p x ^ (N + n) • (F a x - w) ∂μ) := by
    rw [hcenter_identity, smul_sub, smul_smul, inv_mul_cancel₀ (hmass_pos n).ne', one_smul]
  change ‖(mass n)⁻¹ • (∫ x, p x ^ (N + n) • F a x ∂μ) - w‖ < ε
  rw [hdifference, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hmass_pos n).le),
    ← div_eq_inv_mul]
  apply (div_lt_iff₀ (hmass_pos n)).2
  calc
    _ ≤ (ε / 2) * mass n + r ^ n * A := herror
    _ < (ε / 2) * mass n + (ε / 2) * mass n :=
      add_lt_add_right (htail.trans_le (mul_le_mul_of_nonneg_left (hlower n) hεhalf.le)) _
    _ = ε * mass n := by ring

end Langlands.Archimedean
