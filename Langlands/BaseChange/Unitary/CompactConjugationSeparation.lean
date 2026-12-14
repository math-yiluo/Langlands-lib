import Langlands.Analysis.CompactSubgroupDoubleAverage
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Separation by class functions for compact conjugation actions -/

open MeasureTheory
open scoped CompactlySupported

namespace Langlands.BaseChange.Unitary

/-- If a compact group realizes all conjugacies, testing against continuous
compactly supported class functions determines the conjugation averages
and hence all integrals against invariant locally finite measures. -/
def CompactConjugationSeparation : Prop :=
  ∀ {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ρ : Measure K) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
    (j : K →* G), Continuous j →
    (∀ x y : G, ∃ k : K, y⁻¹ * x * y = (j k)⁻¹ * x * j k) →
    ∀ f g : C_c(G, ℂ),
    (∀ q : C_c(G, ℂ), (∀ x y : G, q (y⁻¹ * x * y) = q x) →
      (∫ x, f x * q x ∂μ) = ∫ x, g x * q x ∂μ) →
    (∀ x : G, (∫ k, f ((j k)⁻¹ * x * j k) ∂ρ) = ∫ k, g ((j k)⁻¹ * x * j k) ∂ρ) ∧
    ∀ (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν],
      (∀ k : K, MeasurePreserving (fun x => (j k)⁻¹ * x * j k) ν ν) →
      (∫ x, f x ∂ν) = ∫ x, g x ∂ν

end Langlands.BaseChange.Unitary
