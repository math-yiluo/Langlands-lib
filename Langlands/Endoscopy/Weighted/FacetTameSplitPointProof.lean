import Langlands.Endoscopy.Weighted.FacetChevalleyDescentProof
import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetKPLieGaloisTransportProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Over a tame Galois splitting field of the chart, the rational split bounds
come from the Lie lattices at a Galois-fixed point, with depths scaled by the
ramification index. -/
theorem facetTameSplitPoint : FacetTameSplitPointStatement.{i,x,y,r,u} :=
  facetTameSplitPoint_of_fullLattice kpLieGaloisTransport
    (facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices)

end Langlands.Endoscopy.Weighted.Facet
