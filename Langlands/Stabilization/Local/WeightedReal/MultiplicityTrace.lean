import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Analysis.TracePairingBound

/-! # Uniform trace bounds from compact multiplicity -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.RealReductive Langlands.Archimedean
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- Uniform square sums and trace pairing bounds for unitary integration,
linear in the compact multiplicity constant. -/
def MultiplicityTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (μ : Measure G) [μ.IsHaarMeasure],
    (∀ f : C_c(G, ℂ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (π : HilbertRepresentation.{v,w} G) (C : ℝ), π.IsUnitary →
        HasKTypeMultiplicityBound R π C →
        let T := integratedCompactSupportAction π.action π.continuous_action μ f
        ∀ {ι : Type w} (b : HilbertBasis ι ℂ π.Space) (s : Finset ι),
          (∑ i ∈ s, ‖T (b i)‖ ^ 2) ≤ max C 0 * B ∧
          (∑ i ∈ s, ‖T.adjoint (b i)‖ ^ 2) ≤ max C 0 * B) ∧
    ∀ f : GlobalTestFunction R, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (π : HilbertRepresentation.{v,w} G) (C : ℝ), π.IsUnitary →
        HasKTypeMultiplicityBound R π C →
        HasTracePairingBound (integratedCompactSupportAction π.action π.continuous_action μ
          (globalTestWeight R f)) (max C 0 * B)

end Langlands.Stabilization.Local.WeightedReal
