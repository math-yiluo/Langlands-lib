import Langlands.Endoscopy.Weighted.FacetToralDescentKP
import Langlands.Endoscopy.Weighted.FacetTameOrbitLatticeProof
import Langlands.Endoscopy.Weighted.FacetTameToralLatticeProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

theorem facetToralDescent : FacetToralDescentStatement.{i,x,y,r,u} :=
  facetToralDescentKP facetTameOrbitLattice facetTameToralLattice

end Langlands.Endoscopy.Weighted.Facet
