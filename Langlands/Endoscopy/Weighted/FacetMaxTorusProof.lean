import Langlands.Endoscopy.Weighted.FacetMaxTorusReduction
import Langlands.Endoscopy.Weighted.FacetTameConjugacyProof
import Langlands.Endoscopy.Weighted.FacetNormalizerComparisonProof

/-! # Paired conjugators to maximal split apartments -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u v

/-- Paired conjugators and their inverses for two charts with common transport. -/
theorem facetMaxTorus : FacetMaxTorusStatement.{i,x,y,r,u,v} :=
  facetMaxTorusOfComparison.{i,x,y,r,u,v}
    facetTameConjugacy facetTameConjugacy facetNormalizerComparison facetNormalizerComparison

end Langlands.Endoscopy.Weighted.Facet
