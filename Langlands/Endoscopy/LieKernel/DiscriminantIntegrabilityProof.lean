import Langlands.Endoscopy.LieKernel.DiscriminantIntegrabilityReductionProof
import Langlands.Endoscopy.LieKernel.OrbitalBoundProof

/-! # Integrability of logarithmic discriminant weights -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- Every logarithmic power is locally integrable on regular Cartans and, after
division by the square root of the absolute discriminant, on the Lie algebra. -/
theorem discriminantIntegrability : DiscriminantIntegrabilityStatement.{u} :=
  discriminantIntegrabilityReduction orbitalBound

end Langlands.Endoscopy.LieKernel
