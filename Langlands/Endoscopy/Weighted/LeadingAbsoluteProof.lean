import Langlands.Endoscopy.Weighted.OriginCoreAssembly
import Langlands.Endoscopy.Weighted.OriginIwasawaProof

/-! # Geometric support at a good toral leading term -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The split Lie bound on the conjugated sum forces a factorization through the
centralizer of the leading lift and the stabilizer of the bounds. -/
theorem leadingAbsolute : LeadingAbsoluteStatement.{i,x,y,r,u} :=
  leadingAbsolute_of_originIwasawa originIwasawa

end Langlands.Endoscopy.Weighted.Facet
