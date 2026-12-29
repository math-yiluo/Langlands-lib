import Langlands.Endoscopy.LieKernel.StationaryShift
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Critical regions in local coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

section Linear

variable {F W V : Type*} [NontriviallyNormedField F]
  [NormedAddCommGroup W] [NormedSpace F W] [NormedAddCommGroup V] [NormedSpace F V]
  {D : W →L[F] V}

theorem injective_bound [CompleteSpace F] [FiniteDimensional F W]
    (hD : Function.Injective D) : ∃ K : ℝ, 0 < K ∧ ∀ w, ‖w‖ ≤ K * ‖D w‖ := by
  obtain ⟨K, hK, h⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hD
  refine ⟨K, by exact_mod_cast hK, fun w => ?_⟩
  simpa using h.le_mul_dist w 0

variable [IsUltrametricDist V]

/-- An injective differential gives exact norm equality near the base point. -/
theorem gradient_norm {g : W → V} (hg : HasFDerivAt g D 0) (h₀ : g 0 = 0)
    {K : ℝ} (hK : 0 < K) (hb : ∀ w, ‖w‖ ≤ K * ‖D w‖) :
    ∀ᶠ w in 𝓝 0, ‖g w‖ = ‖D w‖ := by
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).bound
    (show 0 < (2 * K)⁻¹ by positivity)
  filter_upwards [h] with w hw
  by_cases hw₀ : w = 0
  · simp [hw₀, h₀]
  simp only [zero_add, h₀, sub_zero] at hw
  apply norm_eq_of_close
  refine hw.trans_lt ?_
  rw [inv_mul_lt_iff₀ (by positivity : 0 < 2 * K)]
  have := norm_pos_iff.mpr hw₀
  linarith only [this, hb w]

/-- Pull back a ball by the linearized gradient. -/
def band (D : W →L[F] V) {r : ℝ} (hr : 0 < r) : AddSubgroup W where
  carrier := {w | ‖D w‖ ≤ r}
  zero_mem' := by simpa using hr.le
  add_mem' := by
    intro u v hu hv
    change ‖D (u + v)‖ ≤ r
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  neg_mem' := by
    intro u hu
    change ‖D (-u)‖ ≤ r
    rw [map_neg, norm_neg]
    exact hu

theorem band_open (D : W →L[F] V) {r : ℝ} (hr : 0 < r) : IsOpen (band D hr : Set W) := by
  change IsOpen (D ⁻¹' {y | ‖y‖ ≤ r})
  simpa only [closedBall, dist_zero_right] using
    (IsUltrametricDist.isOpen_closedBall (0 : V) hr.ne').preimage D.continuous

theorem band_compact [ProperSpace W] {r : ℝ} (hr : 0 < r) {K : ℝ} (hK : 0 < K)
    (hb : ∀ w, ‖w‖ ≤ K * ‖D w‖) : IsCompact (band D hr : Set W) := by
  apply (isCompact_closedBall (0 : W) (K * r)).of_isClosed_subset
  · exact isClosed_le D.continuous.norm continuous_const
  · intro w hw
    rw [mem_closedBall, dist_zero_right]
    exact (hb w).trans (mul_le_mul_of_nonneg_left hw hK.le)

theorem band_contains (D : W →L[F] V) {r : ℝ} (hr : 0 < r) (w : W)
    (hw : ‖w‖ ≤ r / max 1 ‖D‖) : w ∈ band D hr := by
  have hp : 0 < max 1 ‖D‖ := lt_max_of_lt_left zero_lt_one
  refine (D.le_opNorm w).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg w)).trans
    ((le_div_iff₀ hp).mp hw)

theorem band_small {K : ℝ} (hK : 0 < K) (hb : ∀ w, ‖w‖ ≤ K * ‖D w‖)
    {s : Set W} (hs : s ∈ 𝓝 0) : ∀ᶠ r : ℝ in 𝓝 0, ∀ hr : 0 < r, (band D hr : Set W) ⊆ s := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [gt_mem_nhds (div_pos hε hK)] with r hr' hr w hw
  apply h
  rw [mem_ball, dist_zero_right]
  refine (hb w).trans_lt ((mul_le_mul_of_nonneg_left hw hK.le).trans_lt ?_)
  rw [mul_comm]
  exact (lt_div_iff₀ hK).mp hr'

end Linear

/-- Keep the frequency times the square of the chart radius fixed. -/
theorem choose_radius {C : ℝ} (hC : 0 < C) {P : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∃ R : ℝ, 0 < R ∧ ∀ b : ℝ, R < b → ∃ r, 0 < r ∧ b * r ^ 2 = C ∧ P r := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨C / ε ^ 2, by positivity, ?_⟩
  intro b hb
  have hb' := (show 0 < C / ε ^ 2 by positivity).trans hb
  have hpos := Real.sqrt_pos.mpr (div_pos hC hb')
  refine ⟨_, hpos, ?_, hp ?_ hpos⟩
  · rw [Real.sq_sqrt (div_pos hC hb').le, mul_div_cancel₀ _ hb'.ne']
  · rw [dist_zero_right, Real.norm_of_nonneg hpos.le, Real.sqrt_lt (div_pos hC hb').le hε.le]
    rw [div_lt_iff₀ hb', mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hb

/-- On the shrinking region the cubic error disappears under the character. -/
theorem cubic_trivial {F W V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup W] [NormedSpace F W] [NormedAddCommGroup V] [NormedSpace F V]
    {D : W →L[F] V} {K : ℝ} (hK : 0 < K) (hb : ∀ w, ‖w‖ ≤ K * ‖D w‖)
    (ψ : AddChar F ℂ) (hop : ∀ᶠ t in 𝓝 (0 : F), ψ t = 1)
    {M : ℝ} (hM : 0 ≤ M) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : F, ‖a‖ * r ^ 2 = C → ∀ w, ‖D w‖ ≤ r →
      ∀ t : F, ‖t‖ ≤ M * ‖w‖ ^ 3 → ψ (a * t) = 1 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hop
  have ht : ∀ᶠ r : ℝ in 𝓝 0, C * M * K ^ 3 * r < ε :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simpa))
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with r hr a ha w hw t ht'
  apply h
  rw [dist_zero_right, norm_mul]
  have hw' := (hb w).trans (mul_le_mul_of_nonneg_left hw hK.le)
  calc
    _ ≤ ‖a‖ * (M * (K * r) ^ 3) := by
      refine mul_le_mul_of_nonneg_left (ht'.trans ?_) (norm_nonneg _)
      gcongr
    _ = C * M * K ^ 3 * r := by rw [← ha]; ring
    _ < ε := hr

/-- Restrict a chart measure identity to a compact subregion of the chart. -/
theorem chart_integral {W X : Type*} [MeasurableSpace W] [TopologicalSpace W]
    [BorelSpace W] [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]
    {ν : Measure X} {μ : Measure W} {U : Set W} (hU : MeasurableSet U)
    {c : W → X} (hc : ContinuousOn c U) (hi : InjOn c U) {b : ℝ} (hb : 0 ≤ b)
    (hm : ((ENNReal.ofReal b • μ).restrict U).map c = ν.restrict (c '' U))
    {s : Set W} (hs : s ⊆ U) (hk : IsCompact s) {f : X → ℂ} (hf : Integrable f ν) :
    (∫ x in c '' s, f x ∂ν) = b • ∫ w in s, f (c w) ∂μ := by
  have hfm : AEStronglyMeasurable f (((ENNReal.ofReal b • μ).restrict U).map c) := by
    rw [hm]
    exact hf.aestronglyMeasurable.restrict
  rw [← Measure.restrict_restrict_of_subset (image_mono hs : c '' s ⊆ c '' U), ← hm,
    setIntegral_map (hk.image_of_continuousOn (hc.mono hs)).measurableSet hfm (hc.aemeasurable hU),
    Measure.restrict_restrict' hU, hi.preimage_image_inter hs, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hb]

end Langlands.Endoscopy.LieKernel.Stationary
