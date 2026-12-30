import Langlands.Endoscopy.Weighted.LeadingPositions

/-! # Reduction of finite localization to rational moves -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- Rational descent in each field and comparison of apartments in both
directions suffice for common finite position lists and grade maps. -/
def LeadingPositionsReductionStatement : Prop :=
  FacetPositionDescentStatement.{i,x,y,r,u} →
  FacetPositionDescentStatement.{i,x,y,r,u'} →
  FacetAcrossStatement.{i,x,y,r,u,u'} →
  FacetAcrossStatement.{i,x,y,r,u',u} →
  LeadingPositionsStatement.{i,x,y,r,u,u'}

end Langlands.Endoscopy.Weighted.Facet
