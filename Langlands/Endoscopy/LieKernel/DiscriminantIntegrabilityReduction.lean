import Langlands.Endoscopy.LieKernel.DiscriminantIntegrability
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # Logarithmic discriminant integrability from the orbital bound -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The bound for normalized orbital integrals on one Cartan suffices for both
logarithmic discriminant estimates. -/
def DiscriminantIntegrabilityReductionStatement : Prop :=
  OrbitalBoundStatement.{u} → DiscriminantIntegrabilityStatement.{u}

end Langlands.Endoscopy.LieKernel
