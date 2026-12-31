import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReductionProof
import Langlands.Endoscopy.LieTrace.OrbitalHoweProof
import Langlands.Endoscopy.LieKernel.OrbitalsProof
import Langlands.Endoscopy.LieKernel.OrbitFourierLocalizationProof
import Langlands.Endoscopy.LieKernel.RegularOrbitHeightProof
import Langlands.Endoscopy.LieKernel.RegularTorusCutoffProof
import Langlands.Endoscopy.LieKernel.RegularTorusGrowthProof

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The logarithmic discriminant bound on compact sets for the Fourier density
of a normalized regular orbital integral. -/
theorem orbitDensityBound : OrbitDensityBoundStatement.{u} :=
  OrbitDensityBoundReduction.orbitDensityBoundReduction
    LieTrace.orbitalHowe OrbitalsProof.orbitals OrbitPhase.orbitFourierLocalization
    regularOrbitHeight regularTorusCutoff regularTorusGrowth

end Langlands.Endoscopy.LieKernel
