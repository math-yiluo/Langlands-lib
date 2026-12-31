import Langlands.Endoscopy.Weighted.FacetSlopeDetection
import Langlands.Endoscopy.Weighted.FacetLatticeStep

/-! # An upper bound on the index in one step of the segment -/

namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

universe i x y r u

/-- The index of the full fixer intersection in a short forward step is at
most the corresponding lattice index in depth zero. -/
theorem fixerStepBound : FixerStepBoundStatement.{i,x,y,r,u} :=
  fixerStepBound_of_lattice Chart.Coordinates.lattice_relIndex_of_noCrossing

end Langlands.Endoscopy.Weighted.Facet.Iwahori
