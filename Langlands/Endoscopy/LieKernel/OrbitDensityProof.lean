import Langlands.Endoscopy.LieKernel.OrbitDensityReductionProof
import Langlands.Endoscopy.LieKernel.OrbitRegularDensityProof
import Langlands.Endoscopy.LieKernel.OrbitDensityBoundProof
import Langlands.Endoscopy.LieKernel.OrbitDensityExtensionProof
import Langlands.Endoscopy.LieKernel.RegularLocusProof
import Langlands.Endoscopy.LieKernel.DiscriminantIntegrabilityProof

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The Fourier transform of a normalized regular orbital integral has an invariant
density with the logarithmic discriminant bound on compact sets. -/
theorem orbitDensity : OrbitDensityStatement.{u} :=
  OrbitDensityReduction.orbitDensityReduction
    OrbitRegularDensityProof.orbitRegularDensity
    orbitDensityBound
    orbitDensityExtension
    RegularLocusProof.regularLocus
    discriminantIntegrability

end Langlands.Endoscopy.LieKernel
