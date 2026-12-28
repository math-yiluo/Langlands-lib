import Langlands.Endoscopy.Nonstandard.UnitTransferReduction

/-! # Application of simultaneous comparison to the nonstandard Lie algebra unit -/

namespace Langlands.Endoscopy.Nonstandard

/-- The equal-characteristic fundamental lemma and the comparison of weighted
facet terms imply the full transfer of Lie lattice indicators in characteristic zero,
including existence of matched measures and absolute convergence. -/
def NonstandardUnitApplicationStatement : Prop :=
  Langlands.Ngo.NonstandardStatement.{0,0,0,0,0,0} →
    Weighted.WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,0} →
    NonstandardUnitStatement

end Langlands.Endoscopy.Nonstandard
