import Langlands.Stabilization.Local.WeightedPadic.CharacterReduction
import Langlands.Endoscopy.LieTrace.ConicGermDensity
import Langlands.Endoscopy.Generic.SemisimpleTwistedChart

/-! # Descent from twisted convolution kernels to Lie algebra Fourier estimates -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion

/-- Compact chart geometry and the Lie algebra conic criterion imply
local integrability for scalar-equivariant distributions satisfying the
convolution kernel condition. -/
def LocalDensityDescent : Prop :=
  Endoscopy.Generic.SemisimpleTwistedChartStatement →
  Endoscopy.LieTrace.ConicGermDensityStatement → AdmissibleLocalDensity

#check LocalDensityDescent

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
