import Langlands.Ngo.LinearSpringer.UnitsGenericIso
import Langlands.Ngo.LinearSpringer.UnitsGenericIsoStatement
import Langlands.Ngo.LinearSpringer.SpectralOrderProof
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof

/-! # Proof of `UnitsGenericIsoStatement` -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- `J → J♭` is an isomorphism over `k((t))`. -/
theorem unitsGenericIso : UnitsGenericIsoStatement.{u} :=
  fun P hP hd hs _ _ b b' =>
    isIso_baseChange_unitsMap spectralOrder spectralNormalization P hP hd hs b b'

end Langlands.Ngo.LinearSpringer
