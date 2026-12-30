import Langlands.Representation.RealReductive.InducedExponentCoefficients

/-! # Operator-valued dependence on the inducing parameter -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.RealReductive
open Langlands.RealReductive.InducedTrace
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The compact action is fixed and the group and integrated operators are
entire in operator norm on the Hilbert realization at parameter zero. -/
def InductionEntireStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
    (∀ ν, (action P σ ν).comp R.maximalCompact.subtype =
      (P.normalizedInductionRep σ 0).comp R.maximalCompact.subtype) ∧
    (∀ g : G, AnalyticOnNhd ℂ (fun ν => action P σ ν g) Set.univ) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
      (f : C_c(G, ℂ)), AnalyticOnNhd ℂ (fun ν =>
        integratedCompactSupportAction (action P σ ν) (continuous_action P σ ν) μ f) Set.univ

end Langlands.Stabilization.Local.WeightedReal
