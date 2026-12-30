import Langlands.Endoscopy.Weighted.FacetHeckeDescentStatement
import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Endoscopy.Weighted.FacetHeckeFormula

/-! # Geometric inputs for the construction of common Hecke indices -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Lattice identification, lifting of common motions and descent by one wall
suffice to construct the indices of a graded translation with prescribed height. -/
def HeckeIndexReductionStatement : Prop :=
  FacetKPLatticeStatement.{i,x,y,r,u} →
  IwahoriWeylLiftStatement.{i,x,y,r,u,w} →
  AlcoveStepStatement.{i,x,y,r,u,w} →
  HeckeIndexStatement.{i,x,y,r,u,w}

end Langlands.Endoscopy.Weighted.Facet
