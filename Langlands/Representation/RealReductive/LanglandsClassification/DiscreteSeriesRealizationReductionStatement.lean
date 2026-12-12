import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremStatement
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationFromMinimalExponentsStatement

/-! # Reduction of the discrete-series realization criterion -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

/-- The strict minimal exponent criterion follows from coefficient asymptotics
and the algebraic subquotient theorem. -/
def DiscreteSeriesRealizationReductionStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} →
  AlgebraicSubquotientTheoremStatement.{u, v, w', 0} →
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G),
    DiscreteSeriesRealizationFromMinimalExponentsStatement.{u, v, w, w'} R

end Langlands.RealReductive

