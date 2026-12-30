import Langlands.Endoscopy.Weighted.FacetExtensionProof
import Langlands.Endoscopy.Weighted.FacetLeviInclusion

/-! # Full fixers in an inherited Levi at a transport position -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- A rational Levi point fixes the position exactly when its image in the
ambient group fixes it. -/
theorem leviFixes : LeviFixesStatement.{i,x,y,r,u,w} :=
  leviFixes_of_leviInclusion (leviInclusion_of_facetExtension facetExtensionStatement)

end Langlands.Endoscopy.Weighted.Facet
