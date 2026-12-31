import Langlands.Endoscopy.Weighted.FacetHeckeRealization
import Langlands.Endoscopy.Weighted.FacetHeckeDescentStatement

/-! # Alcove hypotheses for the Bernstein realization -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Bruhat decomposition, the complex Hecke corner and descent by one
separating wall suffice for the single-field Bernstein realization. -/
def BernsteinRealizationReductionStatement : Prop :=
  IwahoriBruhatStatement.{i,x,y,r,u,w} →
  IwahoriHeckeCornerStatement.{i,x,y,r,u,w} →
  AlcoveStepStatement.{i,x,y,r,u,w} →
  BernsteinRealizationStatement.{i,x,y,r,u,w}

end Langlands.Endoscopy.Weighted.Facet
