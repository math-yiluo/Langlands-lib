import Langlands.Endoscopy.Weighted.FacetSplitOppositeFactor
import Langlands.Endoscopy.Weighted.FacetKPLieGaloisTransportProof
import Langlands.Endoscopy.Weighted.FacetChevalleyDescentProof
import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinatesProof

/-! # Right opposite factors in the chart fixer -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The right opposite factor of a relative root element moving the chart
position fixes that position. -/
theorem oppositeFactorFixer : OppositeFactorFixerStatement.{i,x,y,r,u} :=
  oppositeFactorFixer_of_splitLattices kpLieGaloisTransport
    (facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices)

end Langlands.Endoscopy.Weighted.Facet
