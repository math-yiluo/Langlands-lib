import Langlands.Endoscopy.Weighted.FacetRestrictedHeightProof
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof

/-! # Rational motion in a full-rank root subsystem -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- A rational point of the subgroup carries the given positions exactly
when its image in the ambient group carries them. -/
theorem facetExtensionStatement : FacetExtensionStatement.{i,x,y,r,u} :=
  facetExtension_of_pieces subsystemBounds restrictedHeightStatement

end Langlands.Endoscopy.Weighted.Facet
