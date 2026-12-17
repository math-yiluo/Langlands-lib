import Langlands.Ngo.LinearSpringer.GLPicardKernel
import Langlands.GroupScheme.Loop.PicardKernelProof
import Langlands.Ngo.LinearSpringer.SpectralOrderProof
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof
import Langlands.Ngo.LinearSpringer.UnitsLieColengthProof

/-! # The kernel of `P(J) → P(J♭)` for `gl_n`

`GLPicardKernelStatement` follows from `glPicardKernel_of` and the proofs `picardKernel`,
`spectralOrder`, `spectralNormalization` and `unitsLieColength`. -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- The kernel of the map of framed torsor classes induced by `J → J♭` is represented by a
commutative affine group scheme of finite type over `K`, of dimension Serre's invariant `δ`. -/
theorem glPicardKernel : GLPicardKernelStatement.{u} :=
  glPicardKernel_of Langlands.GroupScheme.Loop.picardKernel spectralOrder spectralNormalization
    unitsLieColength

end Langlands.Ngo.LinearSpringer
