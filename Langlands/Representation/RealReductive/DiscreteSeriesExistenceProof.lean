import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesConnectedReductionProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesExistenceProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The compact Cartan criterion on the norm-one group and the infinitesimal character
of every irreducible discrete series with continuous scalar split action. -/
theorem discreteSeriesExistence : DiscreteSeriesExistenceStatement.{u, v, w} R :=
  discreteSeriesConnectedReduction R compactCentreTempered
    (fun hR => compactCentreDerivedProduct (R.zeroReductive hR).identityComponent)
    (fun D => semisimpleDiscreteSeriesExistence D)

end Langlands.RealReductive
