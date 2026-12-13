import Langlands.Representation.RealReductive.IntegralBlattnerConstructionStatement
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverStatement
import Langlands.Representation.RealReductive.BlattnerModelDescentStatement
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityStatement
import Langlands.Representation.RealReductive.BlattnerCartanTraceStatement
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitStatement
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityStatement
import Langlands.Representation.RealReductive.CuspidalRegularMomentStatement
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Reduction of the semisimple parametrization statement to the indicated inputs of WP7A. -/
def SemisimpleDiscreteSeriesParametrizationReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  IntegralBlattnerConstructionStatement.{u, v, w} →
  CompactCartanIntegralCoverStatement.{u, v} R →
  BlattnerModelDescentStatement.{u, v, w} R →
  StrictCoinvariantSquareIntegrabilityStatement.{u, v, w} R →
  BlattnerCartanTraceStatement.{u, v, w} R →
  CompactCartanFormulaOrbitStatement.{u, v} R →
  DiscreteCoefficientCuspidalityStatement.{u, v, w} R →
  CuspidalRegularMomentStatement.{u, v} R →
  DiscreteEllipticOrthogonalityStatement.{u, v, w} R →
  (∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    DiscreteSeriesRegularCharacterStatement.{u, v, w} R) →
  SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} R

end Langlands.RealReductive
