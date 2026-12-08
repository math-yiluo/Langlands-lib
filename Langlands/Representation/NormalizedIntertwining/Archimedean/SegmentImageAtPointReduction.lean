import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint

/-! # Reduction of the archimedean segment image inclusion at a point -/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The cocycle, tempered holomorphy on the closed inversion cone, and holomorphy
and nonvanishing for discrete series when the ordered real-part gaps exceed `−1`
are the analytic inputs. The other inputs are the discrete-series point assertion
in MW §I.8, existence of discrete-series segment quotients and pointwise refinement.
The latter gives coarse holomorphy from refined holomorphy and compares their
values by intertwining isomorphisms. Together these inputs imply the image
inclusion of MW §I.11 (ii) over `ℝ` and `ℂ`. -/
def SegmentImageAtPointReductionStatement : Prop :=
  NormalizedCocycleStatement →
  (TemperedHolomorphyOnClosedCone realParameterSystem ∧
    TemperedHolomorphyOnClosedCone complexParameterSystem) →
  DiscreteSeriesHolomorphyStatement →
  DiscreteSeriesSegmentDiagramAtPointStatement →
  SegmentQuotientExistenceStatement →
  RefinedIntertwiningAtPointStatement →
  SegmentImageAtPointStatement

end Langlands.NormalizedIntertwining.Archimedean
