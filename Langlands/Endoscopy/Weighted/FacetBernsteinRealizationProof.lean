import Langlands.Endoscopy.Weighted.FacetBernsteinAssembly
import Langlands.Endoscopy.Weighted.FacetIwahoriBruhatProof
import Langlands.Endoscopy.Weighted.FacetHeckeDescent
import Langlands.Endoscopy.Weighted.FacetHeckeCornerProof

/-! # The Bernstein quotient and the full alcove invariants -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Realize the Bernstein quotient on the full space of alcove-fixed vectors in
the unramified principal series over the projected height group algebra. -/
theorem bernsteinRealization : BernsteinRealizationStatement.{i,x,y,r,u,w} :=
  bernsteinRealizationReduction iwahoriBruhat iwahoriHeckeCorner alcoveStep

end Langlands.Endoscopy.Weighted.Facet
