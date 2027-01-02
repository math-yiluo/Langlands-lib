import Langlands.Representation.RealReductive.InductionAveragedSection
import Langlands.Representation.RealReductive.SmoothInductionFrechet
import Mathlib.Analysis.Distribution.TestFunction

/-! # Averaging compactly supported tests into smooth induction -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open TopologicalSpace MeasureTheory Langlands.LinearLieGroup
open scoped Distributions

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

/-- Integration against a fixed inducing vector gives a continuous complex-linear
map from ambient tests on any open subset of the units to smooth induction. -/
def InductionTestAveraging : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual) (hσ : σ.IsUnitary)
    (μ : Measure P.inducingSubgroup) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (v : σ.Space) (Ω : Opens 𝔸), (Ω : Set 𝔸) ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸) →
    ∃ A : 𝓓(Ω, ℂ) →L[ℂ] (P.smoothInductionFrechet σ ν hσ).Space,
      ∀ (φ : 𝓓(Ω, ℂ)) (g : G), (A φ).val g =
        ∫ s : P.inducingSubgroup, φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v ∂μ

end Langlands.RealReductive.ParabolicPair
