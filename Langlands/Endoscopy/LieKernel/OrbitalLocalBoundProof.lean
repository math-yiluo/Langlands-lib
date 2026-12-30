import Langlands.Endoscopy.LieKernel.CartanSaturationProof
import Langlands.Endoscopy.LieKernel.CartanSaturationReductionProof

/-! # Local boundedness on one Cartan from the compact saturation estimate -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- Local boundedness of the normalized orbital integral, including at singular limits. -/
theorem orbitalLocalBound : OrbitalLocalBoundStatement.{u} :=
  cartanSaturationReduction cartanSaturation

end Langlands.Endoscopy.LieKernel
