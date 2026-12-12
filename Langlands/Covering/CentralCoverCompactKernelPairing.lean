import Langlands.Analysis.CompactSubgroupAverageDuality
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Detection of pairings by compact right averages -/

noncomputable section

open Filter Function MeasureTheory Set
open Langlands.Analysis.CompactAverage Langlands.CompactRepresentativeWeights

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

/-- If the compact right translates of `φ`, multiplied by `θ`, have a common integrable
majorant, testing all compact averages with finite left-translation weights detects
vanishing of the original pairing. -/
def CompactKernelPairingDetectionStatement
    (E : Type*) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (B : Subgroup E) [CompactSpace B] (ν : Measure B) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] (μ : Measure E) [SFinite μ] : Prop :=
  ∀ {φ θ : E → ℂ} {b : E → ℝ}, Continuous φ → StronglyMeasurable θ → Integrable b μ →
    (∀ g (k : B), ‖φ (g * k) * θ g‖ ≤ b g) →
    (∀ a : C(B, ℂ), a ∈ finiteWeights →
      (∫ g, coverRightCompactKernelAverage B ν a φ g * θ g ∂μ) = 0) →
    Integrable (fun g => φ g * θ g) μ ∧ (∫ g, φ g * θ g ∂μ) = 0

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (B : Subgroup E) [CompactSpace B] (ν : Measure B) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {μ : Measure E} [SFinite μ]

theorem integral_mul_eq_zero_of_finiteWeightAverages :
    CompactKernelPairingDetectionStatement E B ν μ := by
  intro φ θ b hφ hθ hb hbound hzero
  have hφB : Continuous (fun p : E × B => φ (p.1 * (p.2 : E))) :=
    hφ.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  let F (g : E) (k : B) : ℂ := φ (g * k) * θ g
  have hF : StronglyMeasurable (uncurry F) :=
    hφB.stronglyMeasurable.mul (hθ.comp_measurable measurable_fst)
  let : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set E)
  let Ξ : C(B, ℂ) := ⟨fun k => ∫ g, F g k ∂μ, by
    refine continuous_of_dominated (bound := b) (fun k => ?_) (fun k => ?_) hb ?_
    · exact (((hφB.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable).mul
        hθ).aestronglyMeasurable
    · exact Eventually.of_forall fun g => hbound g k
    · exact Eventually.of_forall fun g =>
        (hφB.comp (continuous_const.prodMk continuous_id)).mul continuous_const⟩
  have hswap (a : C(B, ℂ)) :
      (∫ g, coverRightCompactKernelAverage B ν a φ g * θ g ∂μ) =
        ∫ k, a k * Ξ k ∂ν := by
    have hint : Integrable (uncurry fun g k => a k * F g k) (μ.prod ν) := by
      refine ((hb.comp_fst ν).const_mul ‖a‖).mono'
        (((a.continuous.comp continuous_snd).stronglyMeasurable.mul hF).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      change ‖a p.2 * (φ (p.1 * p.2) * θ p.1)‖ ≤ ‖a‖ * b p.1
      rw [norm_mul]
      exact mul_le_mul (a.norm_coe_le_norm _) (hbound p.1 p.2) (norm_nonneg _)
        (norm_nonneg _)
    calc
      (∫ g, coverRightCompactKernelAverage B ν a φ g * θ g ∂μ) =
          ∫ g, ∫ k, a k * F g k ∂ν ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun g => by
          simp only [coverRightCompactKernelAverage, ← integral_mul_const, mul_assoc, F]
      _ = ∫ k, ∫ g, a k * F g k ∂μ ∂ν := integral_integral_swap hint
      _ = ∫ k, a k * Ξ k ∂ν := by simp only [integral_const_mul, Ξ, ContinuousMap.coe_mk]
  let pairing (a : C(B, ℂ)) := ∫ k, (starRingEnd ℂ) (a k) * Ξ k ∂ν
  have hpair : Continuous pairing := continuous_integral_conj_mul ν Ξ
  have hpairZero : pairing = fun _ => 0 :=
    hpair.ext_on (Langlands.Archimedean.dense_finiteWeights_of_compactGroup ν) continuous_const
      (fun a ha => (hswap (star a)).symm.trans (hzero (star a) (finite_star ha)))
  refine ⟨hb.mono' (hφ.stronglyMeasurable.mul hθ).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_), ?_⟩
  · simpa only [Subgroup.coe_one, mul_one] using hbound g 1
  · simpa only [Ξ, ContinuousMap.coe_mk, F, Subgroup.coe_one, mul_one] using
      eq_zero_of_integral_conj_mul_self ν Ξ (congrFun hpairZero Ξ) 1

end Langlands.Covering.CentralCover
