import Langlands.Endoscopy.Weighted.FacetGeometricResidualModelReduction
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof
import Langlands.GroupScheme.IntegralModel.GeometricReductionProof
import Langlands.GroupScheme.Rational.FrobeniusSplitRankProof

/-! # A smooth model bounding the split rank of a descended grading -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The split rank of the connected descended fixed group is bounded by
that of the special fibre of a smooth model of the chart group. -/
theorem geometricResidualModel : GeometricResidualModelStatement.{i,x,y,r,u} := by
  apply geometricResidualModel_of_parameters GroupScheme.IntegralModel.geometricReduction
    GroupScheme.frobeniusSplitRank
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr _ ht hv S _ O h hh z _ _
  exact OriginFibre.tameParameters hp hr ht hv O hh z

end Langlands.Endoscopy.Weighted.Facet
