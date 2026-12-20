import Langlands.Endoscopy.Weighted.LocalDeformationReduction
import Langlands.Endoscopy.Weighted.LogChartsProof

/-!
# The local deformation of the unramified unit

Proof of `LocalDeformationStatement`: the chart realization criterion, the third
conjunct of `logCharts`, discharges the hypothesis of `localDeformation_of`.
-/

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s

/-- Compact reduction, split radius comparison, paired constant separation and the
local realization of the unramified unit. -/
theorem localDeformation : LocalDeformationStatement.{u,v,r,s} :=
  localDeformation_of logCharts.{u,v,r}.2.2

end Langlands.Endoscopy.Weighted.Unramified
