import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationFromMinimalExponentsStatement

/-! # Bifinite coefficient bounds and discrete-series induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The chamber and face asymptotics, the ordinary nilradical quotient theorem
and the strict exponent criterion suffice for the infinitesimal embedding. -/
def ConnectedBifiniteInductionReductionStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} →
  CasselmanNilradicalQuotientStatement.{u, v, w} →
  (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G),
    DiscreteSeriesRealizationFromMinimalExponentsStatement.{u, v, w, w} R) →
  ConnectedBifiniteDiscreteSeriesInductionStatement.{u, v, w}

end Langlands.RealReductive
