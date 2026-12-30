import Langlands.Endoscopy.Weighted.FacetInclusionCentralizerProof

/-! # Equality of joint grade images across fields -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The two fields give the same image on all smaller grades together
with the enclosing grade at the prescribed depth. -/
theorem inclusionImage : InclusionImageStatement.{i,x,y,r,u,u',w} :=
  inclusionImage_of_centralizer inclusionCentralizer inclusionCentralizer

end Langlands.Endoscopy.Weighted.Facet
