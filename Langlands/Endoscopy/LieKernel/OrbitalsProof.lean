import Langlands.Endoscopy.LieKernel.OrbitalsReductionProof
import Langlands.Endoscopy.LieKernel.OrbitalBoundReductionProof
import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.OrbitalLocalBoundProof

/-! # Normalized regular orbital integrals -/

namespace Langlands.Endoscopy.LieKernel.OrbitalsProof

universe u

/-- Absolute convergence, conjugation invariance, local constancy on the regular locus,
compact support on Cartans and uniform boundedness for each test function. -/
theorem orbitals : OrbitalsStatement.{u} :=
  orbitals_of_orbitalBound
    (orbitalBoundReduction CartanProper.cartanProperness orbitalLocalBound)

end Langlands.Endoscopy.LieKernel.OrbitalsProof
