import Langlands.Analysis.OperatorTraceStrongContinuity
import Langlands.Geometry.Manifold.LieGroupPowerExpansion
import Langlands.Representation.Archimedean.CompactWeightedOrbit

noncomputable section

open Filter Function Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold MeasureTheory Set
open scoped Manifold Topology

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν]
  {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

local notation "e" => extChartAt I (1 : G)

/-- Nonnegative real weights of unit mass with a uniform tail bound outside
identity chart balls of radius `r / (n + 1)`. -/
def HasUnitMassChartTail (a : ℕ → C(K, ℂ)) (r D : ℝ) : Prop :=
  0 ≤ D ∧ (∀ n k, a n k = (↑‖a n k‖ : ℂ)) ∧ (∀ n, (∫ k, ‖a n k‖ ∂ν) = 1) ∧
    ∀ (n : ℕ) (k : K), (k : G) ∉ identityChartBall I (r / ((n : ℝ) + 1)) →
      ‖a n k‖ ≤ D / ((n : ℝ) + 1)

/-- Unit mass weights with a vanishing uniform bound outside shrinking chart balls
form an approximate identity for continuous vector-valued functions. -/
theorem tendsto_integral_smul_of_chartTail [NormedSpace ℂ V] (F : G → V) (hF : Continuous F)
    (a : ℕ → C(K, ℂ)) {r D : ℝ} (hweights : HasUnitMassChartTail I ν a r D) :
    Tendsto (fun n => ∫ k, a n k • F (k : G) ∂ν) atTop (𝓝 (F 1)) := by
  obtain ⟨hD, ha, hmass, htail⟩ := hweights
  let Z : C(K, V) := ⟨fun k => F (k : G) - F 1,
    (hF.comp continuous_subtype_val).sub continuous_const⟩
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : ContinuousAt (fun y => F ((e).symm y)) (e 1) := by
    apply hF.continuousAt.comp
    exact (continuousOn_extChartAt_symm (I := I) (1 : G)).continuousAt
      ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (mem_extChartAt_target _))
  have hnear : ∀ᶠ y in 𝓝 (e 1), F ((e).symm y) ∈ Metric.ball (F 1) (ε / 2) := by
    apply he.tendsto
    rw [(e).left_inv (mem_extChartAt_source _)]
    exact Metric.ball_mem_nhds _ (half_pos hε)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [(hden.const_div_atTop r).eventually (Iio_mem_nhds hρ),
    (hden.const_div_atTop (D * ‖Z‖)).eventually (Iio_mem_nhds (half_pos hε))] with n hn hnε
  have hA : Integrable (a n) ν :=
    (a n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : ∫ k, a n k ∂ν = 1 := calc
    _ = ∫ k, (↑‖a n k‖ : ℂ) ∂ν := integral_congr_ae (Eventually.of_forall (ha n))
    _ = (↑(∫ k, ‖a n k‖ ∂ν) : ℂ) := Complex.ofRealCLM.integral_comp_comm hA.norm
    _ = _ := by rw [hmass, Complex.ofReal_one]
  have hFint : Integrable (fun k : K => a n k • F (k : G)) ν :=
    ((a n).continuous.smul (hF.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff : (∫ k, a n k • Z k ∂ν) = (∫ k : K, a n k • F (k : G) ∂ν) - F 1 := by
    simp only [Z, ContinuousMap.coe_mk, smul_sub]
    rw [integral_sub hFint (hA.smul_const _), integral_smul_const, h₁, one_smul]
  rw [dist_eq_norm, ← hdiff]
  have hpoint (k : K) :
      ‖a n k • Z k‖ ≤ ‖a n k‖ * (ε / 2) + D * ‖Z‖ / ((n : ℝ) + 1) := by
    rw [norm_smul]
    by_cases hk : (k : G) ∈ identityChartBall I (r / ((n : ℝ) + 1))
    · have hsmall : ‖Z k‖ < ε / 2 := by
        have hdist : dist (e (k : G)) (e 1) < ρ :=
          (show dist (e (k : G)) (e 1) < r / ((n : ℝ) + 1) from hk.2).trans hn
        have h : F ((e).symm (e (k : G))) ∈ Metric.ball (F 1) (ε / 2) := hρsub hdist
        rwa [(e).left_inv hk.1, Metric.mem_ball, dist_eq_norm] at h
      exact (mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · calc
        _ ≤ (D / ((n : ℝ) + 1)) * ‖Z‖ :=
          mul_le_mul (htail n k hk) (Z.norm_coe_le_norm k) (norm_nonneg _) (by positivity)
        _ = D * ‖Z‖ / ((n : ℝ) + 1) := div_mul_eq_mul_div _ _ _
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hmaj : Integrable (fun k : K => ‖a n k‖ * (ε / 2) + D * ‖Z‖ / ((n : ℝ) + 1)) ν :=
    (hA.norm.mul_const _).add (integrable_const _)
  refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall hpoint)).trans_lt ?_
  rw [integral_add (hA.norm.mul_const _) (integrable_const _), integral_mul_const, hmass, one_mul,
    integral_const, probReal_univ, one_smul]
  exact (add_lt_add_of_le_of_lt le_rfl hnε).trans_eq (add_halves ε)

/-- Weighted orbit averages that converge to the identity on every vector
preserve the limit of their trace pairing with a trace-class operator. -/
theorem operatorTrace_compactWeightedOrbit_tendsto
    [InnerProductSpace ℂ V] (π : G →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
    (a : ℕ → C(K, ℂ)) {r D : ℝ} (hweights : HasUnitMassChartTail I ν a r D)
    (B : V →L[ℂ] V) (hB : IsTraceClass B) :
    Tendsto (fun n => operatorTrace ((compactWeightedOrbit ν π hπ
      ⟨Subtype.val, continuous_subtype_val⟩ (a n)).comp B)) atTop (𝓝 (operatorTrace B)) := by
  let T (n : ℕ) := compactWeightedOrbit ν π hπ ⟨Subtype.val, continuous_subtype_val⟩ (a n)
  have hstrong (v : V) : Tendsto (fun n => T n v) atTop (𝓝 (v)) := by
    simpa only [T, compactWeightedOrbit_apply, ContinuousMap.coe_mk, map_one, one_apply_eq_self]
      using tendsto_integral_smul_of_chartTail I ν (fun g => π g v)
        (hπ.comp (continuous_id.prodMk continuous_const)) a hweights
  obtain ⟨M, hM⟩ := banach_steinhaus (g := T) fun v => by
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto (fun n => T n v) (hstrong v)).exists_norm_le
    exact ⟨C, fun n => hC _ (mem_range_self n)⟩
  have htrace := operatorTrace_comp_tendsto_of_strong (A₀ := ContinuousLinearMap.id ℂ V) B hB
    (le_max_right M 0) (Eventually.of_forall fun n => (hM n).trans (le_max_left M 0)) hstrong
  simpa only [T, ContinuousLinearMap.id_comp] using htrace

end Langlands.Archimedean
