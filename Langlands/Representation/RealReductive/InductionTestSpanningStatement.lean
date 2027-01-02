import Langlands.Representation.RealReductive.InductionAveragedSection
import Langlands.Representation.RealReductive.SmoothInductionFrechet
import Mathlib.Analysis.Distribution.TestFunction

/-! # Spanning smooth induction by ambient test averages -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open TopologicalSpace MeasureTheory Langlands.LinearLieGroup
open scoped Distributions

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

/-- For finite-dimensional inducing data, every smooth section is a finite sum
of sections obtained by integrating scalar tests against fixed vectors. -/
def InductionTestSpanning : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual) (_hσ : σ.IsUnitary)
    [FiniteDimensional ℂ σ.Space]
    (μ : Measure P.inducingSubgroup) [μ.IsHaarMeasure]
    (Ω : Opens 𝔸), (Ω : Set 𝔸) = Set.range (Units.val : 𝔸ˣ → 𝔸) →
    ∀ F : P.normalizedInductionSmooth σ ν,
    ∃ (d : ℕ) (v : Fin d → σ.Space) (a : Fin d → 𝓓(Ω, ℂ))
      (S : Fin d → P.normalizedInductionSmooth σ ν), F = ∑ i, S i ∧
      ∀ i g, (S i).val g = ∫ s : P.inducingSubgroup,
        a i (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s (v i) ∂μ

end Langlands.RealReductive.ParabolicPair
