import Langlands.Endoscopy.Weighted.FacetIwahoriLiftReduction
import Langlands.Endoscopy.Weighted.FacetAnisotropicChartBoundsReduction
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetKPLieGaloisTransportProof
import Langlands.Endoscopy.Weighted.FacetChevalleyDescentProof
import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinatesProof

/-! # Realization of the common Iwahori–Weyl group on the chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- The rational normalizer realizes precisely the common Iwahori–Weyl motions. -/
theorem iwahoriWeylLift : IwahoriWeylLiftStatement.{i,x,y,r,u,w} :=
  iwahoriWeylLift_of_anisotropicChartBounds
    (anisotropicChartBounds_of_tameSplit
      (facetTameSplitLattice_of_fieldPoint facetTameSplitField
        (facetTameSplitPoint_of_fullLattice kpLieGaloisTransport
          (facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices))))

end Langlands.Endoscopy.Weighted.Facet
