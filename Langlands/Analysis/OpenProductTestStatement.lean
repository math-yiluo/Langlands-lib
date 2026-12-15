import Langlands.Analysis.Local.OpenKernelQuotientCount
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
namespace Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure Topology

/-- Extension of a test on the first factor of an open product, normalized for
integration against functions constant in the compact direction. -/
def OpenProductTestStatement : Prop :=
  ∀ (E H L : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [CompactSpace L] [SecondCountableTopology L]
    (j : H × L →* E), IsOpenEmbedding j →
    ∀ (μ : Measure E) [IsHaarMeasure μ] (ν : Measure H) [IsHaarMeasure ν],
    ∃ c : ℝ, 0 < c ∧ ∀ f : H → ℂ, Continuous f → HasCompactSupport f →
      ∃ k : E → ℂ, Continuous k ∧ HasCompactSupport k ∧
        (∀ x, k (j x) = c • f x.1) ∧ (∀ x ∉ j.range, k x = 0) ∧
        (∀ (x : E) (l : L), k (x * j (1, l)) = k x ∧ k (j (1, l) * x) = k x) ∧
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
          (u : E → W), (∀ (a : H) (l : L), u (j (a, l)) = u (j (a, 1))) →
          (∫ x, k x • u x ∂μ) = ∫ a, f a • u (j (a, 1)) ∂ν

end Langlands.QuotientIntegration
