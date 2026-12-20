import Langlands.Ngo.Hitchin.LinearSpectralStrataReduction
import Langlands.Ngo.Hitchin.SpectralNormalizationReduction
import Langlands.Ngo.Hitchin.NormalizationMultidegreeProof
import Langlands.AlgebraicGeometry.NormalizationKernelProof
import Langlands.AlgebraicGeometry.SerreDeltaSpecializationProof

/-! # Normalization strata and Picard components of the linear spectral curves -/

universe u

namespace Langlands.Ngo.Hitchin

/-- On the generically regular open of a represented finite type linear Hitchin
base, the positive-rank spectral curve has a universal normalization with
locally constant invariants and closed upper defect strata, and every geometric
fibre has framed kernel dimension equal to the defect, surjective Picard
pullback and the multidegree component isomorphism. -/
theorem linearSpectralStrata : LinearSpectralStrataStatement.{u} :=
  linearSpectralStrata_of_normalization
    (spectralNormalization_of_serreDeltaSpecialization
      Langlands.AlgebraicGeometry.serreDeltaSpecialization)
    Langlands.AlgebraicGeometry.normalizationKernel
    normalizationMultidegreeProof

end Langlands.Ngo.Hitchin
