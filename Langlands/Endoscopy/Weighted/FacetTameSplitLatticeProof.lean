import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetTameSplitPointProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Over a finite tame Galois splitting field, the rational split bounds of a
normalized chart are the pullbacks of the Moy–Prasad Lie lattices at a
Galois-fixed point, with depths scaled by the ramification index. -/
theorem facetTameSplitLattice : FacetTameSplitLatticeStatement.{i,x,y,r,u} :=
  facetTameSplitLattice_of_fieldPoint facetTameSplitField facetTameSplitPoint

end Langlands.Endoscopy.Weighted.Facet
