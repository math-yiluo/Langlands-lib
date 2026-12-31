import Langlands.Endoscopy.LieKernel.DensityReductionProof
import Langlands.Endoscopy.LieKernel.OrbitDensityProof
import Langlands.Endoscopy.LieKernel.OrbitalsProof
import Langlands.Endoscopy.LieTrace.OrbitalHoweProof

/-! # Joint Fourier densities of normalized orbital integrals -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The Fourier densities admit a jointly locally constant representative on regular
pairs, invariant in each variable, with the compact discriminant estimate. -/
theorem density : DensityStatement.{u} :=
  DensityReduction.densityReduction orbitDensity LieTrace.orbitalHowe OrbitalsProof.orbitals

end Langlands.Endoscopy.LieKernel
