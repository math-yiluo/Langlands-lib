import Langlands.Analysis.CompactSubgroupAverageDuality
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTrace
import Langlands.Representation.CompactRepresentativeWeights
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Approximation by compact left-finite tests -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open MeasureTheory MeasureTheory.Measure Set
open Langlands.Analysis.CompactAverage Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open scoped CompactlySupported Pointwise Topology

section CompactAverages

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]

private theorem exists_finiteWeight_average_near
    (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ))) (F : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ finiteWeights (K := K), ‖(∫ k, a k • F k ∂ν) - F 1‖ < ε := by
  have hU : {k : K | ‖F k - F 1‖ < ε / 2} ∈ 𝓝 (1 : K) :=
    (isOpen_lt (F.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simpa using half_pos hε)
  obtain ⟨b, hbU, hb₁, hb₂⟩ := CompactSmoothAverage.exists_normalized_weight ν (1 : K) hU
  have hb : ‖(∫ k, b k • F k ∂ν) - F 1‖ ≤ ε / 2 :=
    CompactSmoothAverage.norm_integral_average_sub_le_of_support ν b F (F 1) hb₁ hb₂
      (fun k hk => (hbU k hk).le)
  let δ := ε / 2 / (‖F‖ + 1)
  have hpos : 0 < ‖F‖ + 1 := by positivity
  obtain ⟨a, ha, hab⟩ := hd.exists_dist_lt b (div_pos (half_pos hε) hpos : 0 < δ)
  have hab' : ‖a - b‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hint (c : C(K, ℂ)) : Integrable (fun k => c k • F k) ν :=
    (c.continuous.smul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff : ‖(∫ k, a k • F k ∂ν) - ∫ k, b k • F k ∂ν‖ ≤ ‖a - b‖ * ‖F‖ := by
    rw [← integral_sub (hint a) (hint b)]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun k => a k • F k - b k • F k) (C := ‖a - b‖ * ‖F‖)
      (Filter.Eventually.of_forall fun k => by
        rw [← sub_smul, norm_smul]
        exact mul_le_mul ((a - b).norm_coe_le_norm k) (F.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _))
  have hlt : ‖a - b‖ * ‖F‖ < ε / 2 := by
    calc
      _ ≤ ‖a - b‖ * (‖F‖ + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ < δ * (‖F‖ + 1) := mul_lt_mul_of_pos_right hab' hpos
      _ = ε / 2 := div_mul_cancel₀ _ hpos.ne'
  refine ⟨a, ha, ?_⟩
  have ht := dist_triangle (∫ k, a k • F k ∂ν) (∫ k, b k • F k ∂ν) (F 1)
  simp only [dist_eq_norm] at ht
  linarith

end CompactAverages

section TestFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K]
  (ν : Measure K) [IsFiniteMeasure ν]

/-- Average a compactly supported test function on the left by a continuous
weight on the compact subgroup. -/
def compactLeftAverage (a : C(K, ℂ)) (f : G →C_c ℂ) : G →C_c ℂ := by
  let F : C(G, ℂ) := weightLinearMap (ψ := f) ν f.continuous a
  have hF : HasCompactSupport (weightedAverage ν a f) :=
    hasCompactSupport_weightedAverage (ψ := f) ν a f.hasCompactSupport
  exact ⟨F, hF⟩

variable [ν.IsMulLeftInvariant]

theorem finiteDimensional_compactLeftTranslateSpan_compactLeftAverage
    {a : C(K, ℂ)} (ha : a ∈ finiteWeights (K := K)) (f : G →C_c ℂ) :
    FiniteDimensional ℂ (compactLeftTranslateSpan K (compactLeftAverage ν a f).toContinuousMap) := by
  let L := weightLinearMap ν f.continuous
  have : FiniteDimensional ℂ (orbitSpan leftRegular a) := ha
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan leftRegular a).map L)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨leftRegular k a, action_mem_orbitSpan leftRegular k a, ?_⟩
  ext x
  change weightedAverage ν (fun c : K => a (k⁻¹ * c)) f x = weightedAverage ν a f ((k : G)⁻¹ * x)
  simpa only [Subgroup.coe_inv] using
    (weightedAverage_mul_left ν a f k⁻¹ x).symm

variable [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

include ν in
/-- When finite translation weights are uniformly dense on the compact
subgroup, compactly supported continuous tests are approximated in `L¹` by
tests with finite-dimensional span under left translation. -/
theorem exists_compactLeftFinite_integralNear
    (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ))) (f : G →C_c ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : G →C_c ℂ, FiniteDimensional ℂ (compactLeftTranslateSpan K f'.toContinuousMap) ∧
      (∫ x, ‖f' x - f x‖ ∂μ) < ε := by
  let S := (K : Set G) * tsupport f
  have hS : IsCompact S := (isCompact_subgroup (C := K)).mul f.hasCompactSupport
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : C(K, C(S, ℂ)) :=
    (⟨fun p : K × S => f ((p.1 : G)⁻¹ * (p.2 : G)),
      f.continuous.comp ((continuous_subtype_val.comp continuous_fst).inv.mul
        (continuous_subtype_val.comp continuous_snd))⟩ : C(K × S, ℂ)).curry
  let δ := ε / (μ.real S + 1)
  have hdenom : 0 < μ.real S + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hdenom
  obtain ⟨a, ha, hnear⟩ := exists_finiteWeight_average_near ν hd F hδ
  let f' := compactLeftAverage ν a f
  refine ⟨f', finiteDimensional_compactLeftTranslateSpan_compactLeftAverage ν ha f, ?_⟩
  have hpoint (x : S) : ‖f' x - f x‖ ≤ δ := by
    have hint : Integrable (fun k => a k • F k) ν :=
      (a.continuous.smul F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : (((∫ k, a k • F k ∂ν) - F 1) : C(S, ℂ)) x = f' x - f x := by
      change (ContinuousMap.evalCLM ℂ (M := ℂ) x) (∫ k, a k • F k ∂ν) - F 1 x = _
      rw [← (ContinuousMap.evalCLM ℂ (M := ℂ) x).integral_comp_comm hint]
      change (∫ k : K, a k * f ((k : G)⁻¹ * x.val) ∂ν) - f (((1 : K) : G)⁻¹ * x.val) = _
      simp only [Subgroup.coe_one, inv_one, one_mul]
      rfl
    rw [← he]
    exact (((∫ k, a k • F k ∂ν) - F 1) : C(S, ℂ)).norm_coe_le_norm x |>.trans hnear.le
  have hoff (x : G) (hx : x ∉ S) : ‖f' x - f x‖ = 0 := by
    have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx ⟨1, K.one_mem, x, h, one_mul x⟩)
    change ‖weightedAverage ν a f x - f x‖ = 0
    rw [weightedAverage_eq_zero_of_notMem ν hx, hz, sub_zero, norm_zero]
  have hfint : IntegrableOn (fun x => ‖f' x - f x‖) S μ :=
    ((f'.continuous.sub f.continuous).norm.integrable_of_hasCompactSupport
      (f'.hasCompactSupport.sub f.hasCompactSupport).norm).integrableOn
  calc
    _ = ∫ x in S, ‖f' x - f x‖ ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    _ ≤ ∫ _ in S, δ ∂μ :=
      setIntegral_mono_on hfint (integrableOn_const hS.measure_ne_top)
        hS.isClosed.measurableSet (fun x hx => hpoint ⟨x, hx⟩)
    _ = μ.real S * δ := by rw [setIntegral_const, smul_eq_mul]
    _ < ε := calc
      _ < (μ.real S + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hdenom.ne']

end TestFunctions

end Langlands.Archimedean
