import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Uniqueness of the trace at a test function -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- At a fixed test function and subgroup measure a Hilbert action has
at most one trace. -/
def HasTraceUniqueStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (_R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (c c' : ℂ),
    HasTraceOn π.action H μ f c → HasTraceOn π.action H μ f c' → c = c'

end Langlands.RealReductive
