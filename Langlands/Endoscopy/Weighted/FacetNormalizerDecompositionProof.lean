import Langlands.Endoscopy.Weighted.FacetOppositeFactorFixerProof

/-! # Integral normalizer representatives for parabolic cells -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Every parabolic cell admits a representative normalizing the prescribed
split torus and integral at the special base point. -/
theorem normalizerDecomposition : NormalizerDecompositionStatement.{i,x,y,r,u,w} :=
  normalizerDecomposition_of_oppositeFactorFixer oppositeFactorFixer

end Langlands.Endoscopy.Weighted.Facet
