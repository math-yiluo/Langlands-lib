import Langlands.Geometry.Building.TorusFiltration.BaseMoyPrasadStatement
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements

/-! # Descent implication for the torus Moy–Prasad isomorphism -/

universe u

namespace Langlands.Geometry.Building

/-- The torus descent step in KP Theorem 13.5.1 (1). The degree-one vanishing in corrected
Corollary B.10.14 supplies point representatives of fixed classes. Together with the
bijectivity clause of Proposition B.10.16, it implies the base-field statement. -/
def MinimalCongruentBaseMoyPrasadDescentStatement : Prop :=
  MinimalCongruentCohomologyStatement.{u} →
    MinimalCongruentMoyPrasadBijectiveStatement.{u} →
      MinimalCongruentBaseMoyPrasadStatement.{u}

end Langlands.Geometry.Building
