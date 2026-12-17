import Langlands.Ngo.LinearSpringer.NormalizationColengthOfSpectral
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof

/-! # Serre's δ invariant as a length over the disc

`NormalizationColengthStatement` follows from `normalizationColength_of_spectral` and the proofs
`spectralOrder` and `spectralNormalization` of the statements on the spectral order and on
its normalization. -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- `B♭/B` has finite length over `k[[t]]`, equal to Serre's invariant `δ`. -/
theorem normalizationColength : NormalizationColengthStatement.{u} :=
  normalizationColength_of_spectral spectralOrder spectralNormalization

end Langlands.Ngo.LinearSpringer
