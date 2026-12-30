import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.OrbitalBoundReductionProof
import Langlands.Endoscopy.LieKernel.OrbitalLocalBoundProof

/-! # Harish-Chandra's bound on one Cartan -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- For coherent measures, the normalized orbital integral of a Schwartz–Bruhat test is
bounded on the regular points with the same rational centralizer as a fixed regular point. -/
theorem orbitalBound : OrbitalBoundStatement.{u} :=
  orbitalBoundReduction CartanProper.cartanProperness orbitalLocalBound

end Langlands.Endoscopy.LieKernel
