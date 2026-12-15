import Langlands.Representation.RealReductive.CuspidalRegularMomentProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesExistenceReductionProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The compact Cartan criterion for a connected linear semisimple group with finite centre,
using square integrability of all Hilbert coefficients. -/
theorem semisimpleDiscreteSeriesExistence :
    SemisimpleDiscreteSeriesExistenceStatement.{u, v, w} R :=
  semisimpleDiscreteSeriesExistenceReduction R (semisimpleDiscreteSeriesParametrization R)
    (discreteCoefficientCuspidality R) (cuspidalRegularMoment R)

end Langlands.RealReductive
