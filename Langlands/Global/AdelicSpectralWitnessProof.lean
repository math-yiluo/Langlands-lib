import Langlands.Global.AdelicCyclicSpectralEigenfunctionProof
import Langlands.Global.WeightedSquareIntegrableModerateGrowthProof

set_option autoImplicit false

namespace Langlands.Global

/-- A nonzero log-square-integrable automorphic witness in the orthogonal complement of
the family in `SpectralWitnessStatement`, the abstract form of Delorme's Lemma 7.10. -/
theorem spectralWitness : SpectralWitnessStatement :=
  spectralWitness_of_reduction cyclicSpectralEigenfunction weightedSquareIntegrableModerateGrowth

end Langlands.Global
