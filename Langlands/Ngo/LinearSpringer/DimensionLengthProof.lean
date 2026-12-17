import Langlands.Ngo.LinearSpringer.DimensionLengthOfSpectral
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof

/-! # Dimension as length for `GL_n` (Ngô §3.6.3)

`DimensionLengthStatement` follows from `dimensionLength_of_spectral` and the proofs
`spectralOrder` and `spectralNormalization` of the statements on the spectral order and on
its normalization. -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- Some `t^N B♭` lies in `B`. For every such `N`, the length of `B♭/t^N B♭` is the length of
`B/t^N B♭` plus `δ`. Reduction is surjective on units of `B♭`, and a unit comes from `B` exactly
when its reduction comes from a unit of the image of `B`. -/
theorem dimensionLength : DimensionLengthStatement.{u} :=
  dimensionLength_of_spectral spectralOrder spectralNormalization

end Langlands.Ngo.LinearSpringer
