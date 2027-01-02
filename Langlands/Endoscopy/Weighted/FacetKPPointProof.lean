import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Endoscopy.Weighted.FacetKPLatticeProof
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetKPLatticePoint
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof

/-! # The point of the reduced building attached to a normalized chart position -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- At a position of the realized transport, a single point has the chart's
Lie lattices at every rational depth and the chart's full fixer as its
bounded stabilizer. -/
theorem facetKPPoint : FacetKPPointStatement.{i,x,y,r,u} :=
  facetKPPoint_of_pieces facetKPLattice kpAdjointCompatible kpLatticePoint
    FixesRational.fixesRational

end Langlands.Endoscopy.Weighted.Facet
