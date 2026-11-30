import Langlands.Global.AdelicCyclicDistributionVectorProof
import Langlands.Global.AdelicCyclicDistributionVectorAutomorphyProof

namespace Langlands.Global

/-- Cyclic spectral eigenfunctions on the adelic rational quotient, in the weighted
dual-closure form of `CyclicSpectralEigenfunctionStatement`. -/
theorem cyclicSpectralEigenfunction : CyclicSpectralEigenfunctionStatement :=
  cyclicSpectralEigenfunction_of_distributionVectors
    cyclicIrreducibleDistributionVector irreducibleDistributionVectorAutomorphy

end Langlands.Global
