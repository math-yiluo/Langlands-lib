import Langlands.Representation.RealReductive.CentrallyFiniteFunctionConstantTermStatement
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityStatement
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Reduction of inverse-coefficient cuspidality to order-zero coefficient decay and
vanishing of the constant term of a rapidly decreasing centre-finite function. -/
def DiscreteCoefficientCuspidalityReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    SquareIntegrableCoefficientDecayStatement.{u,v,w} R) →
  (∀ P : ParabolicPair R, P.CentrallyFiniteFunctionConstantTermStatement) →
  DiscreteCoefficientCuspidalityStatement.{u,v,w} R

end Langlands.RealReductive
