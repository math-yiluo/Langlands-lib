import Langlands.Ngo.Hitchin.SpectralNormalizationReduction
import Langlands.AlgebraicGeometry.SerreDeltaSpecializationProof

universe u

namespace Langlands.Ngo.Hitchin

/-- Ngô §5.1. The universal normalization of the spectral family and
the locally closed strata of constant normalization defect. -/
theorem spectralNormalization : SpectralNormalizationStatement.{u} :=
  spectralNormalization_of_serreDeltaSpecialization
    Langlands.AlgebraicGeometry.serreDeltaSpecialization

end Langlands.Ngo.Hitchin
