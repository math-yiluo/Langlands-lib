import Langlands.Endoscopy.LieKernel.OrbitalTruncationProof
import Langlands.Endoscopy.LieKernel.CartanTruncationProof
import Langlands.Endoscopy.LieKernel.AdjointOverlapProof
import Langlands.Endoscopy.LieTrace.OrbitalHoweProof

/-! # No singular part in the Fourier transform of a regular orbital integral -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- A locally integrable density for a regular orbital Fourier transform on
tests supported in the regular locus represents that transform on every test. -/
theorem orbitDensityExtension : OrbitDensityExtensionStatement.{u} :=
  OrbitalTruncation.reduction cartanTruncation adjointOverlap LieTrace.orbitalHowe

end Langlands.Endoscopy.LieKernel
