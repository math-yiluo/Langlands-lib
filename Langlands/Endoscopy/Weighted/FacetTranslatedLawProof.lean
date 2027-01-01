import Langlands.Endoscopy.Weighted.FacetTranslatedLawReduction
import Langlands.Endoscopy.Weighted.FacetHeightLawProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The joint law of the translated height and the permutation of the
enclosing grade is independent of the local field. -/
theorem translatedLaw : TranslatedLawStatement.{i,x,y,r,u,u',w} :=
  translatedLaw_of_heightLaw heightLaw

end Langlands.Endoscopy.Weighted.Facet
