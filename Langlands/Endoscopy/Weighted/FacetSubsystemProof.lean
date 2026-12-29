import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof

/-! # Restriction of a realized Lie chart to a same-torus subgroup -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The subgroup chart realizes the restricted transport and pulls back both
Lie lattices, with leading terms compatible under extension by zero. -/
theorem subsystemStatement : SubsystemStatement.{i,x,y,r,u} :=
  subsystem_of_pieces subsystemChart subsystemTransportStatement subsystemLatticeStatement

end Langlands.Endoscopy.Weighted.Facet
