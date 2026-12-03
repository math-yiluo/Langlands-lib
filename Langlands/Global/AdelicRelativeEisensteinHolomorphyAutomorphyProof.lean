import Langlands.Global.AdelicParabolicSliceAutomorphyProof
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyReduction

/-! # Automorphy of continued relative Eisenstein series at holomorphic points

The normalized Levi slice criterion gives automorphy on the ambient parabolic quotient
from the automorphy of the continued slices on the Levi. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Every value of the continued relative Eisenstein series in the common pointwise
holomorphy domain is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)`. -/
theorem relativeEisensteinHolomorphyAutomorphy : RelativeEisensteinHolomorphyAutomorphyStatement :=
  relativeEisensteinHolomorphyAutomorphyReduction parabolicSliceAutomorphyCriterion

end Langlands.Global
