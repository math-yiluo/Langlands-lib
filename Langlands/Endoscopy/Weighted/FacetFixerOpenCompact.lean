import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.BruhatTits.RationalPoints.AdjointEntryBoundedness

/-! # Full facet fixers are open and compact -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Full fixers are open and compact in the topology of rational points. -/
theorem fullFixerTopology : FixerTopologyStatement.{i,x,y,r,u} :=
  fixerTopology_of_adjointEntryBoundedness
    BruhatTits.RationalPoints.adjointEntryBoundedness.{u}

end Langlands.Endoscopy.Weighted.Facet
