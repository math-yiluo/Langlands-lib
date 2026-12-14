import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem discreteSeriesParametrization : DiscreteSeriesParametrizationStatement.{u,v,w} R :=
  discreteSeriesParametrizationReduction R (fun _ => compactCentreDerivedProduct _)
    (fun _ => compactCartanExponential _) compactCartanExponential
    (fun _ => semisimpleDiscreteSeriesParametrization _)

end Langlands.RealReductive
