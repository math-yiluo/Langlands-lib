import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeProof
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Multiplicity one and the positive-root bound for the lowest compact type of a
labelled discrete series on the connected norm-one group of an inner-type group. -/
theorem discreteSeriesLowestKType
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : DiscreteSeriesLowestKTypeStatement.{u,v,w} R :=
  discreteSeriesLowestKTypeReduction R (discreteSeriesParametrization R)
    (fun D => semisimpleDiscreteSeriesLowestKType D)
    (fun hR => compactCentreDerivedProduct (R.zeroReductive hR))

end Langlands.RealReductive
