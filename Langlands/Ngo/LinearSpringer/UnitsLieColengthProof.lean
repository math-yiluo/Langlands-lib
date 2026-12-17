import Langlands.Ngo.LinearSpringer.UnitsLieColengthOfSpectral
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof

/-! # The Lie algebra colength of `B^× → (B♭)^×` over the disc

`UnitsLieColengthStatement` follows from `unitsLieColength_of_spectral` and the proofs
`spectralOrder` and `spectralNormalization` of the statements on the spectral order and on
its normalization. -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- The normalization has a basis of size `deg P`. For every pair of finite bases, the cokernel
of `Lie J → Lie J♭` has finite length over `k[[t]]`, equal to Serre's invariant `δ`. -/
theorem unitsLieColength : UnitsLieColengthStatement.{u} :=
  unitsLieColength_of_spectral spectralOrder spectralNormalization

end Langlands.Ngo.LinearSpringer
