import Langlands.Endoscopy.Weighted.FacetHyperspecialSpecial
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixerProof

/-! # Specialness of the origin for a primitive test pinning -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u g

/-- **The origin is special.** For a test pinning of an integral local Levi datum at a good
residue characteristic, the origin of the chart of every expansion is a special point. By
`testFixer` every integral point of the model `C.B` fixes the origin, and
`testSpecialStatement_of_testFixerStatement` turns this into specialness of the origin. -/
theorem testSpecialStatement : TestSpecialStatement.{i,x,y,r,u,g} :=
  testSpecialStatement_of_testFixerStatement testFixer

end Langlands.Endoscopy.Weighted.Facet
