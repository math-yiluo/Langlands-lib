import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemmaProof
import Langlands.Shimura.Unitary.UnitaryRegularSphericalFundamentalLemmaOfUniformProof

/-! # Regular spherical matching on unramified unitary charts -/

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange.Unitary

/-- Every spherical base change on a standard unramified unitary chart matches
all spherical tests at regular semisimple elements. -/
theorem unitaryRegularSphericalFundamentalLemma : UnitaryRegularSphericalFundamentalLemma :=
  unitaryRegularSphericalFundamentalLemmaOfUniform unramifiedSimilitudeRegularFundamentalLemma

end Langlands.Shimura.UnitaryFundamentalLemma
