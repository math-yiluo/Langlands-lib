import Langlands.Stabilization.Local.WeightedPadic.SemistandardChambers

/-! # From apartment charts to compatible parabolics for descent -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v w

/-- Reduction of the two descent constructions to a common apartment for the
inducing representatives and the rational chart construction in an apartment. -/
def DescentGeometryReductionStatement : Prop :=
  SemistandardChambersStatement.{v,w} → SemistandardChambersStatement.{v,0} →
  SemistandardTraceOrbitsStatement.{u,v} → DescentGeometryStatement.{u,v,w}

#check DescentGeometryReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
