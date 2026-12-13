import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityStatement
import Langlands.Representation.RealReductive.CuspidalRegularMomentStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Reduction of the semisimple existence statement to the indicated inputs of WP7A. -/
def SemisimpleDiscreteSeriesExistenceReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} R →
  DiscreteCoefficientCuspidalityStatement.{u, v, w} R →
  CuspidalRegularMomentStatement.{u, v} R →
  SemisimpleDiscreteSeriesExistenceStatement.{u, v, w} R

end Langlands.RealReductive
