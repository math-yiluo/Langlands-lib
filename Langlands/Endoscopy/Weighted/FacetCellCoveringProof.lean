import Langlands.Endoscopy.Weighted.FacetNormalizerDecompositionProof
import Langlands.Endoscopy.Weighted.FacetNormalizerCarrying

/-! # A finite covering by parabolic cells with realized targets -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Finitely many integral representatives realizing cell targets suffice to
cover all rational points by their parabolic cells. -/
theorem cellCovering : CellCoveringStatement.{i,x,y,r,u,w} :=
  cellCovering_of_normalizer normalizerDecomposition normalizerCarryingStatement

end Langlands.Endoscopy.Weighted.Facet
