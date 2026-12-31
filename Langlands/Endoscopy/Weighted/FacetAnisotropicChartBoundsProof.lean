import Langlands.Endoscopy.Weighted.FacetAnisotropicChartBoundsReduction
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetTameSplitPointProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Every rational group element preserves the geometric Lie bounds in a chart
whose roots vanish on all invariant rational directions. -/
theorem anisotropicChartBounds : AnisotropicChartBoundsStatement.{i,x,y,r,u} :=
  anisotropicChartBounds_of_tameSplit
    (facetTameSplitLattice_of_fieldPoint facetTameSplitField facetTameSplitPoint)

end Langlands.Endoscopy.Weighted.Facet
