import Langlands.Endoscopy.Weighted.FacetSubgroupApartmentReduction
import Langlands.Endoscopy.Weighted.FacetToralDetectionProof
import Langlands.Endoscopy.Weighted.FacetToralDescentProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

theorem facetSubgroupApartment : FacetSubgroupApartmentStatement.{i,x,y,r,u} :=
  facetSubgroupApartmentReduction facetToralDetection facetToralDescent

end Langlands.Endoscopy.Weighted.Facet
