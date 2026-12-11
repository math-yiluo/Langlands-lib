import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLineContinuation
import Langlands.Global.Factors.HeckeCompletedLFunctionPoles

/-! # Clearing the rank-two finite Whittaker pole -/

noncomputable section

set_option autoImplicit false

open Filter Set
open Langlands.Global Langlands.LocalFactor.Archimedean
open scoped NNReal Topology

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]

local notation "P" => Fin 2 → ℂ

/-- The finite root factor in Corollary II.2.4 in rank two. -/
def kpRankTwoFiniteRootLFactor (n : ℕ) (k : InfinitePlace K → Fin 2 → ℤ)
    (s : InfinitePlace K → P) (Λ : ℂ → ℂ) (ν : P) : ℂ :=
  kpFiniteRootLFunction n k s 0 1 Λ ((n : ℂ) * kpRankTwoRootGap ν)

theorem kpRankTwo_positive_roots :
    (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by
  decide

/-- The product of raw complex Jacquet values can be chosen nonzero at the
base parameters of the finite Whittaker limit. -/
theorem exists_kpRankTwoComplexJacquetTestFamily
    (k : InfinitePlace K → Fin 2 → ℤ) (s : InfinitePlace K → P) :
    ∃ F : InfinitePlace K → P → Langlands.GeneralLinear 2 ℂ → ℂ,
      (∀ w, IsKPComplexFlatFamily (k w) (F w)) ∧
      ∏ w, kpComplexCoordinateJacquetIntegral (F w (s w)) ≠ 0 := by
  classical
  have h (w : InfinitePlace K) :
      ∃ F : P → Langlands.GeneralLinear 2 ℂ → ℂ,
        IsKPComplexFlatFamily (k w) F ∧ kpComplexCoordinateJacquetIntegral (F (s w)) ≠ 0 := by
    obtain ⟨ε, φ, hε, hφ, _, hJ⟩ :=
      KPComplexOpenCell.exists_jacquetIntegral_ne_zero (k w) (s w)
    exact ⟨KPComplexOpenCell.openCellSection (k w) ε φ,
      KPComplexOpenCell.isKPComplexFlatFamily_openCellSection (k w) hε hφ, hJ⟩
  choose F hF hJ using h
  exact ⟨F, hF, Finset.prod_ne_zero_iff.mpr fun w _ => hJ w⟩

variable {n : ℕ} [NeZero n]

/-- Near a point at which the shifted root character is the idele norm,
the rank-two finite root factor is eventually nonzero on the analytic
domain of the completed factor, and clearing by the root coordinate gives
a finite limit. -/
theorem tendsto_kpRankTwoFiniteRootLFactor_mul_rootGap
    (k : InfinitePlace K → Fin 2 → ℤ) (s : InfinitePlace K → P)
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    {V : Set P} {ν₀ : P}
    (hV : ∀ ν ∈ V, AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν))
    (hroot : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * kpRankTwoRootGap ν₀) =
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) :
    (∀ᶠ ν in 𝓝[V] ν₀, kpRankTwoFiniteRootLFactor n k s Λ ν ≠ 0) ∧
      ∃ b : ℂ, Tendsto
        (fun ν => (kpRankTwoRootGap ν - kpRankTwoRootGap ν₀) *
          kpRankTwoFiniteRootLFactor n k s Λ ν)
        (𝓝[V] ν₀) (𝓝 b) := by
  classical
  let t (ν : P) := (n : ℂ) * kpRankTwoRootGap ν
  let γ (w : InfinitePlace K) :=
    gammaComplex.shift ((n : ℂ) * (s w 0 - s w 1) +
      (((n : ℤ) * (k w 0 - k w 1)).natAbs : ℂ) / 2)
  let Γ (z : ℂ) := ∏ w, (γ w).denominator z
  have hL (ν : P) : kpRankTwoFiniteRootLFactor n k s Λ ν = Λ (t ν) * Γ (t ν) := by
    unfold kpRankTwoFiniteRootLFactor kpFiniteRootLFunction Γ γ t
    simp only [Langlands.LocalFactor.ReciprocalEntire.denominator_shift, add_assoc]
  obtain ⟨c, hc, hc0, he⟩ := (heckeCompletedLFunctionPoles_proof K χ Λ hΛ (t ν₀)).1 (Or.inr hroot)
  have htcont : Continuous t :=
    continuous_const.mul kpRankTwoRootGap.toContinuousLinearMap.continuous
  have ht : Tendsto t (𝓝[V] ν₀) (𝓝 (t ν₀)) :=
    htcont.continuousAt.continuousWithinAt
  have he' : ∀ᶠ ν in 𝓝[V] ν₀, (t ν - t ν₀) * Λ (t ν) = c (t ν) := by
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with ν hν hνV
    exact hν (hV ν hνV)
  have hne : ∀ᶠ ν in 𝓝[V] ν₀, (t ν - t ν₀) * Λ (t ν) ≠ 0 := by
    filter_upwards [he', ht.eventually (hc.continuousAt.eventually_ne hc0)] with ν hν heν
    rw [hν]
    exact heν
  have ht' : Tendsto t (𝓝[V] ν₀) (𝓝[≠] (t ν₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht ?_
    exact hne.mono fun ν hν => sub_ne_zero.mp (left_ne_zero_of_mul hν)
  have hΓne : ∀ᶠ ν in 𝓝[V] ν₀, Γ (t ν) ≠ 0 := by
    have hγ : ∀ w : InfinitePlace K, ∀ᶠ ν in 𝓝[V] ν₀, (γ w).denominator (t ν) ≠ 0 :=
      fun w => ht'.eventually ((γ w).denominator_eventually_ne_zero (t ν₀))
    filter_upwards [eventually_all.mpr hγ] with ν hν
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hν w
  refine ⟨?_, ?_⟩
  · filter_upwards [hne, hΓne] with ν hν hΓν
    rw [hL]
    exact mul_ne_zero (right_ne_zero_of_mul hν) hΓν
  have hΓ : Continuous Γ := continuous_finsetProd _ fun w _ => (γ w).entire.continuous
  have hCg : Tendsto (fun ν => c (t ν) * Γ (t ν)) (𝓝[V] ν₀) (𝓝 (c (t ν₀) * Γ (t ν₀))) :=
    (hc.continuousAt.tendsto.comp ht).mul (hΓ.continuousAt.tendsto.comp ht)
  refine ⟨(n : ℂ)⁻¹ * (c (t ν₀) * Γ (t ν₀)), (hCg.const_mul (n : ℂ)⁻¹).congr' ?_⟩
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  filter_upwards [he'] with ν hν
  rw [hL, ← hν]
  dsimp only [t]
  rw [← mul_sub]
  field_simp

/-- The rank-two limit in Corollary II.2.4 gives a local bound after
clearing by the root coordinate. Here `J` is the product of the selected
complex Jacquet values at the base parameters. -/
theorem bounded_kpRankTwoFiniteWhittaker_mul_rootGap
    (k : InfinitePlace K → Fin 2 → ℤ) (s : InfinitePlace K → P)
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    {V : Set P} {ν₀ : P} {Φ : P → ℂ} {J L : ℂ} (hJ : J ≠ 0)
    (hV : ∀ ν ∈ V, AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν))
    (hroot : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * kpRankTwoRootGap ν₀) =
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ))
    (hlimit : Tendsto (fun ν => Φ ν * (kpRankTwoFiniteRootLFactor n k s Λ ν)⁻¹ * J)
      (𝓝[V] ν₀) (𝓝 L)) :
    ∃ C : ℝ, ∀ᶠ ν in 𝓝[V] ν₀, ‖(kpRankTwoRootGap ν - kpRankTwoRootGap ν₀) * Φ ν‖ ≤ C := by
  obtain ⟨hne, b, hb⟩ := tendsto_kpRankTwoFiniteRootLFactor_mul_rootGap k s hΛ hV hroot
  have hclear : Tendsto (fun ν => (kpRankTwoRootGap ν - kpRankTwoRootGap ν₀) * Φ ν)
      (𝓝[V] ν₀) (𝓝 (b * L * J⁻¹)) := by
    refine ((hb.mul hlimit).mul_const J⁻¹).congr' ?_
    filter_upwards [hne] with ν hν
    field_simp
  let C := ‖b * L * J⁻¹‖ + 1
  have hC : ‖b * L * J⁻¹‖ < C := lt_add_one _
  exact ⟨C, (hclear.norm.eventually (gt_mem_nhds hC)).mono fun _ h => h.le⟩

end Langlands.KazhdanPatterson
