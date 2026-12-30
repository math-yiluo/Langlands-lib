import Langlands.Stabilization.Geometric.Descent.WeylIntegralityLocalProof
import Langlands.Stabilization.Geometric.Descent.DescendantLevelsLocalProof

/-! # Hyperspecial descendant levels outside the specified places -/

universe u

namespace Langlands.Stabilization.Geometric.Descent

/-- Arthur's conclusions following (1.5), including the local factorization
comparing two conjugators. -/
theorem descendantLevelsStatement : DescendantLevelsStatement.{u} :=
  descendantLevelsStatement_of_local weylIntegrality localDescendantLevels

end Langlands.Stabilization.Geometric.Descent
