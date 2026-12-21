import Langlands.Endoscopy.Weighted.RegularToralOrbitClosedReduction
import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhoodProof
import Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof
import Langlands.Endoscopy.Weighted.RegularToralCommutingProof

/-! # Closed rational adjoint orbits of geometrically regular toral Lie vectors -/

namespace Langlands.Endoscopy.Weighted.RationalLie

universe u

/-- Over a nonarchimedean local field of either characteristic, the rational adjoint orbit of
any geometrically regular toral Lie vector of a connected reductive group is closed. -/
theorem regularToralOrbitClosed : RegularToralOrbitClosedStatement.{u} :=
  regularToralOrbitClosed_of_inputs adjointSlice regularToralSemisimple regularToralCommutingFinite

end Langlands.Endoscopy.Weighted.RationalLie
