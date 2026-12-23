import Langlands.Global.GeneralLinearResidualConcentrationScaling

/-! # Two distances in the decay of a Gram test -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- The two decay denominators, for the source and the reflected target. -/
def pairedScale (s : Z) (τ : W) (T : ℝ) (z : Z) : ℝ :=
  (1 + ‖T • (z - s)‖) * (1 + ‖T • (reflectedHeight z ∘ τ - s)‖)

theorem continuous_reflected_comp (τ : W) : Continuous (fun z : Z => reflectedHeight z ∘ τ) :=
  continuous_pi fun i => (Complex.continuous_conj.comp (continuous_apply (τ i))).neg

theorem continuous_pairedScale (s : Z) (τ : W) (T : ℝ) : Continuous (pairedScale s τ T) :=
  (continuous_const.add ((continuous_id.sub continuous_const).const_smul T).norm).mul
    (continuous_const.add (((continuous_reflected_comp τ).sub continuous_const).const_smul T).norm)

theorem one_le_pairedScale (s : Z) (τ : W) (T : ℝ) (z : Z) : 1 ≤ pairedScale s τ T z :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))

private theorem mul_distance_le_pairedScale (s : Z) (τ : W) {T : ℝ} (ht : 1 ≤ T) (z : Z) :
    T * (‖z - s‖ + ‖reflectedHeight z ∘ τ - s‖) ≤ pairedScale s τ T z := by
  unfold pairedScale
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
  linarith [show 0 ≤ T * ‖z - s‖ * (T * ‖reflectedHeight z ∘ τ - s‖) by positivity]

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Divide a plane kernel by part of the decay coming from both tests. -/
def pairedKernel (x : ℝ → D.Centre) (H : ℝ → E → ℂ) (s : Z) (τ : W) (m : ℕ) (T : ℝ) (v : E) : ℂ :=
  H T v / (pairedScale s τ T (D.planeParameter (x T) v) : ℂ) ^ m

theorem norm_pairedKernel (x : ℝ → D.Centre) (H : ℝ → E → ℂ) (s : Z) (τ : W) (m : ℕ) (T : ℝ) (v : E) :
    ‖D.pairedKernel x H s τ m T v‖ = ‖H T v‖ / pairedScale s τ T (D.planeParameter (x T) v) ^ m := by
  rw [pairedKernel, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (one_le_pairedScale _ _ _ _))]

theorem integrable_pairedKernel (x : ℝ → D.Centre) {H : ℝ → E → ℂ} (s : Z) (τ : W)
    (m : ℕ) {T : ℝ} (hi : Integrable (H T)) : Integrable (D.pairedKernel x H s τ m T) := by
  have hc := (Complex.continuous_ofReal.comp ((continuous_pairedScale s τ T).comp
    (D.continuous_planeParameter (x T)))).pow m
  refine hi.norm.mono' (hi.aestronglyMeasurable.div₀ hc.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_pairedKernel]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_pairedScale _ _ _ _))

variable {D} {x : ℝ → D.Centre} {H : ℝ → IntervalCentreEuclideanSpace D.m D.d → ℂ}
    {q N m : ℕ} {s : Fin b → ℂ} {τ : Equiv.Perm (Fin b)}

/-- Only an order estimate near a matching exponent is needed in addition
 to the global polynomial bound. -/
def HasLocalPlaneBound (D : HeightIntervalChart b) (x : ℝ → D.Centre)
    (H : ℝ → IntervalCentreEuclideanSpace D.m D.d → ℂ)
    (s : Z) (q m : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z in 𝓝 s, ∀ T : ℝ, 1 ≤ T → ∀ v, D.planeParameter (x T) v = z →
    ‖H T v‖ ≤ A * T ^ q * ‖z - s‖ ^ m

private theorem paired_global (hg : D.HasScaledPlaneGrowth x H q N)
    (hl : reflectedHeight s ∘ τ = s → D.HasLocalPlaneBound x H s q m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 1 ≤ T → ∀ v,
      let z := D.planeParameter (x T) v
      ‖H T v‖ ≤ M * T ^ q * (1 + ‖z‖) ^ N * (‖z - s‖ + ‖reflectedHeight z ∘ τ - s‖) ^ m := by
  obtain ⟨A,ha,hA⟩ := hg
  let r := fun z : Z => ‖z - s‖ + ‖reflectedHeight z ∘ τ - s‖
  have hr (z) : ‖z - s‖ ≤ r z := le_add_of_nonneg_right (norm_nonneg _)
  have hr₀ (z) : 0 ≤ r z := (norm_nonneg _).trans (hr z)
  obtain ⟨B,hb,hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 s, ∀ T : ℝ, 1 ≤ T → ∀ v,
      D.planeParameter (x T) v = z → ‖H T v‖ ≤ B * T ^ q * (1 + ‖z‖) ^ N * r z ^ m := by
    by_cases h : reflectedHeight s ∘ τ = s
    · obtain ⟨B,hb,hB⟩ := hl h
      refine ⟨B,hb,?_⟩
      filter_upwards [hB] with z hz T ht v hv
      exact (hz T ht v hv).trans (mul_le_mul
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
        (pow_le_pow_left₀ (norm_nonneg _) (hr z) m) (by positivity) (by positivity))
    have hp : 0 < r s := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    have hc : Continuous r := (continuous_id.sub continuous_const).norm.add
      ((continuous_reflected_comp τ).sub continuous_const).norm
    let δ := r s / 2
    have hδ : 0 < δ := half_pos hp
    refine ⟨A / δ ^ m, by positivity, ?_⟩
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show δ < r s from half_lt_self hp))]
      with z hz T ht v hv
    have he := hA T ht v
    rw [hv] at he
    calc
      _ ≤ _ := he
      _ = A / δ ^ m * T ^ q * (1 + ‖z‖) ^ N * δ ^ m := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hB
  refine ⟨max B (A / δ ^ m), hb.trans (le_max_left _ _), fun T ht v => ?_⟩
  let z := D.planeParameter (x T) v
  change ‖H T v‖ ≤ max B (A / δ ^ m) * T ^ q * (1 + ‖z‖) ^ N * r z ^ m
  have := hr₀ z
  by_cases h : dist z s < δ
  · exact (hδ' h T ht v rfl).trans (by gcongr; exact le_max_left _ _)
  rw [dist_eq_norm] at h
  calc
    _ ≤ _ := hA T ht v
    _ = A / δ ^ m * T ^ q * (1 + ‖z‖) ^ N * δ ^ m := by unfold z; field_simp
    _ ≤ _ := by gcongr; exact le_max_right _ _; exact (le_of_not_gt h).trans (hr z)

theorem HasScaledPlaneGrowth.paired (hg : D.HasScaledPlaneGrowth x H q N)
    (hl : reflectedHeight s ∘ τ = s → D.HasLocalPlaneBound x H s q m) :
    D.HasScaledPlaneGrowth x (D.pairedKernel x H s τ m) (q - m) N := by
  obtain ⟨M,hm,hM⟩ := paired_global hg hl
  refine ⟨M,hm,fun T ht v => ?_⟩
  let z := D.planeParameter (x T) v
  let r := ‖z - s‖ + ‖reflectedHeight z ∘ τ - s‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hp := one_pos.trans_le (one_le_pairedScale s τ T z)
  rw [norm_pairedKernel, div_le_iff₀ (pow_pos hp m)]
  calc
    _ ≤ M * T ^ q * (1 + ‖z‖) ^ N * r ^ m := hM T ht v
    _ ≤ M * T ^ (q - m + m) * (1 + ‖z‖) ^ N * r ^ m := by gcongr; omega
    _ = M * T ^ (q - m) * (1 + ‖z‖) ^ N * (T * r) ^ m := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_distance_le_pairedScale s τ ht z) m) (by positivity)

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
