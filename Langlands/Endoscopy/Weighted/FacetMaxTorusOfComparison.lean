import Langlands.Endoscopy.Weighted.FacetNormalizerComparison
import Langlands.Endoscopy.Weighted.FacetTameConjugacy

/-! # Reduction of paired maximal apartments to a comparison of normalizers -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u v

/-- Single-field conjugacy and the twisted comparison in both field orders
suffice for the paired maximal apartment assertion. -/
def FacetMaxTorusOfComparisonStatement : Prop :=
  FacetTameConjugacyStatement.{i,x,y,r,u} →
  FacetTameConjugacyStatement.{i,x,y,r,v} →
  FacetNormalizerComparisonStatement.{i,x,y,r,u,v} →
  FacetNormalizerComparisonStatement.{i,x,y,r,v,u} →
  FacetMaxTorusStatement.{i,x,y,r,u,v}

end Langlands.Endoscopy.Weighted.Facet
