import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.CompactRepresentativeMatrixType

/-! # Lower bounds for Hilbert space tests on families with small compact displacement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory MeasureTheory.Measure Set Langlands.CompactRepresentativeWeights
open scoped InnerProductSpace Topology

namespace Langlands.Archimedean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : G →* (H →L[ℂ] H))

/-- Unit vectors displaced by at most a quarter on a fixed neighborhood. -/
def smallDisplacementSet (U : Set K) : Set H :=
  {x | ‖x‖ = 1 ∧ ∀ k ∈ U, ‖R (k : G) x - x‖ ≤ 1 / 4}

include ν in
theorem exists_finiteRank_smallDisplacement (hR : IsContinuousRepresentation R)
    (hadm : IsAdmissible R K) (hn : ∀ (k : K) x, ‖R (k : G) x‖ = ‖x‖)
    {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ A : H →L[ℂ] H, FiniteDimensional ℂ A.range ∧
      ∀ x ∈ smallDisplacementSet K R U, ‖A x - x‖ ≤ 1 / 2 := by
  obtain ⟨b, hbU, hb₁, hb₂⟩ := CompactSmoothAverage.exists_normalized_weight ν (1 : K) hU
  obtain ⟨a, ha, hab⟩ := (dense_finiteWeights_of_compactGroup ν).exists_dist_lt b
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let j : C(K, G) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨compactWeightedOrbit ν R hR j a, ?_, ?_⟩
  · obtain ⟨d, σ, F, u, hσ, rfl, hF⟩ := exists_leftRegular_matrixType ha
    exact finiteDimensional_range_compactWeightedOrbit K ν R hR σ F
      (fun k t v => by rw [hF, leftRegular_apply]) hadm hσ u
  rintro x ⟨hx, hd⟩
  let F : C(K, H) := ⟨fun k => R (k : G) x,
    hR.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hb : ‖(∫ k, b k • F k ∂ν) - x‖ ≤ 1 / 4 :=
    CompactSmoothAverage.norm_integral_average_sub_le_of_support ν b F x hb₁ hb₂
      (fun k hk => hd k (hbU k hk))
  have hint (c : C(K, ℂ)) : Integrable (fun k => c k • F k) ν :=
    integrable_compactWeightedOrbit ν R hR j c x
  have hab' : ‖a - b‖ < 1 / 4 := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hdiff : ‖(∫ k, a k • F k ∂ν) - ∫ k, b k • F k ∂ν‖ ≤ 1 / 4 := by
    rw [← integral_sub (hint a) (hint b)]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun k => a k • F k - b k • F k) (C := 1 / 4)
      (Filter.Eventually.of_forall fun k => by
        rw [← sub_smul, norm_smul, show ‖F k‖ = 1 from (hn k x).trans hx, mul_one]
        exact ((a - b).norm_coe_le_norm k).trans hab'.le)
  change ‖(∫ k, a k • F k ∂ν) - x‖ ≤ 1 / 2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ k, b k • F k ∂ν) _).trans (by linarith)

section Test
variable {V W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (j T : V → H) (J : V → W)

omit [CompleteSpace H] in
private theorem test_bound_of_compact (hd : DenseRange T)
    (he : ∀ u v, ⟪T u, j v⟫_ℂ = ⟪J u, J v⟫_ℂ) {S : Set H} (hs : IsCompact S) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, ‖j v‖ = 1 → (∃ x ∈ S, ‖x - j v‖ ≤ 1 / 2) → b ≤ ‖J v‖ ^ 2 := by
  classical
  have hcov : S ⊆ ⋃ u, Metric.ball (T u) (1 / 4) := by
    intro x _
    obtain ⟨u, hu⟩ := hd.exists_dist_lt x (show (0 : ℝ) < 1 / 4 by norm_num)
    exact mem_iUnion.mpr ⟨u, hu⟩
  obtain ⟨s, hs⟩ := hs.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  let C := (∑ u ∈ s, ‖J u‖) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨(1 / 4 / C) ^ 2, by positivity, fun v hv h => ?_⟩
  obtain ⟨x, hx, hxv⟩ := h
  obtain ⟨u, hu⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hu, hxu⟩ := mem_iUnion.mp hu
  have h₁ : ‖j v - T u‖ ≤ 3 / 4 := by
    rw [← dist_eq_norm]
    have h₀ : dist x (T u) < 1 / 4 := hxu
    rw [← dist_eq_norm, dist_comm] at hxv
    linarith [dist_triangle (j v) x (T u)]
  have h₂ : ‖⟪j v - T u, j v⟫_ℂ‖ ≤ 3 / 4 := by
    apply (norm_inner_le_norm _ _).trans
    rwa [hv, mul_one]
  have h₃ : ‖J u‖ ≤ C := (Finset.single_le_sum (f := fun a => ‖J a‖)
      (fun _ _ => norm_nonneg _) hu).trans (le_add_of_nonneg_right zero_le_one)
  have h₄ : ‖⟪T u, j v⟫_ℂ‖ ≤ C * ‖J v‖ := by
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
  have h₅ := norm_add_le ⟪j v - T u, j v⟫_ℂ ⟪T u, j v⟫_ℂ
  rw [← inner_add_left, sub_add_cancel, inner_self_eq_norm_sq_to_K, hv] at h₅
  norm_num at h₅
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hC, mul_comm]
  linarith

include ν in
/-- A test whose pairing is represented by a dense family has a uniform
positive squared norm on vectors with small compact displacement. -/
theorem exists_test_bound_smallDisplacement (hR : IsContinuousRepresentation R)
    (hadm : IsAdmissible R K) (hn : ∀ (k : K) x, ‖R (k : G) x‖ = ‖x‖)
    (hd : DenseRange T) (he : ∀ u v, ⟪T u, j v⟫_ℂ = ⟪J u, J v⟫_ℂ)
    {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, j v ∈ smallDisplacementSet K R U → b ≤ ‖J v‖ ^ 2 := by
  obtain ⟨A, hA, ha⟩ := exists_finiteRank_smallDisplacement K ν R hR hadm hn hU
  let S := Metric.closedBall (0 : A.range) 2
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨b, hb, h⟩ := test_bound_of_compact j T J hd he (hs.image continuous_subtype_val)
  refine ⟨b, hb, fun v hv => h v hv.1 ?_⟩
  have he' := ha (j v) hv
  refine ⟨A (j v), ⟨⟨A (j v), j v, rfl⟩, ?_, rfl⟩, he'⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖A (j v)‖ ≤ 2
  linarith [hv.1, norm_sub_norm_le (A (j v)) (j v)]

end Test
end Langlands.Archimedean
