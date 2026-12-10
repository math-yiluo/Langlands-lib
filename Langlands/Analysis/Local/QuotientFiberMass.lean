import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Weil integration on sets with constant fiber mass -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G]

/-- The part of `A` in the right coset `H g`, expressed in coordinates `h ↦ h g`. -/
def rightCosetFiber (H : Subgroup G) (A : Set G) (g : G) : Set H :=
  (fun h : H => h.val * g) ⁻¹' A

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {ν : Measure (LeftQuotient H)}

/-- The Weil mass of a measurable set with constant fiber mass is that mass times
the quotient measure of its image. -/
theorem IsCompatible.measure_eq_mul_of_constant_fiber_mass
    (hν : IsCompatible H μG μH ν) (hH : IsClosed (H : Set G)) {A : Set G}
    (hA : MeasurableSet A) (him : MeasurableSet (leftQuotientMap H '' A))
    (c : ℝ≥0∞)
    (hc : ∀ g ∈ A, μH (rightCosetFiber H A g) = c) :
    μG A = c * ν (leftQuotientMap H '' A) := by
  have haverage :
      quotientAverageENNReal H μH (A.indicator 1) =
        (leftQuotientMap H '' A).indicator (fun _ => c) := by
    funext q
    by_cases hq : q ∈ leftQuotientMap H '' A
    · obtain ⟨g, hg, rfl⟩ := hq
      rw [indicator_of_mem (mem_image_of_mem (leftQuotientMap H) hg)]
      change (∫⁻ h : H, A.indicator 1 (h.val * g) ∂μH) = c
      calc
        _ = ∫⁻ h : H, (rightCosetFiber H A g).indicator 1 h ∂μH := by
          apply lintegral_congr
          intro h
          by_cases hm : h.val * g ∈ A
          · rw [indicator_of_mem hm, indicator_of_mem (show h ∈ rightCosetFiber H A g from hm)]
            rfl
          · rw [indicator_of_notMem hm,
              indicator_of_notMem (show h ∉ rightCosetFiber H A g from hm)]
        _ = μH (rightCosetFiber H A g) :=
          lintegral_indicator_one (hA.preimage (continuous_subtype_val.mul_const g).measurable)
        _ = c := hc g hg
    · rw [indicator_of_notMem hq]
      induction q using Quotient.inductionOn with
      | h g =>
        rw [quotientAverageENNReal_mk, ← lintegral_zero (μ := μH)]
        refine lintegral_congr fun h => indicator_of_notMem (fun hh => hq ?_) _
        exact ⟨h.val * g, hh, leftQuotientMap_subgroup_mul H h g⟩
  rw [← lintegral_indicator_one hA, hν.lintegral_eq_lintegral_quotientAverageENNReal hH _
    (measurable_one.indicator hA), haverage, lintegral_indicator_const him]

/-- An open subgroup has mass equal to the mass of its intersection with the
fiber subgroup times the mass of its image in the quotient. -/
theorem IsCompatible.measure_openSubgroup_eq_mul
    (hν : IsCompatible H μG μH ν) (hH : IsClosed (H : Set G)) (J : OpenSubgroup G) :
    μG (J : Set G) = μH (J.toSubgroup.subgroupOf H : Set H) *
      ν (compactOpenQuotientOrbit H J) := by
  apply hν.measure_eq_mul_of_constant_fiber_mass hH J.isOpen.measurableSet
    (isOpen_compactOpenQuotientOrbit H J).measurableSet
  intro g hg
  congr 1
  ext h
  change h.val * g ∈ J.toSubgroup ↔ h.val ∈ J.toSubgroup
  exact J.toSubgroup.mul_mem_cancel_right hg

end Langlands.QuotientIntegration
