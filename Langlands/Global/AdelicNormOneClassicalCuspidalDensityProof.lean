import Langlands.Global.AdelicNormOneClassicalCuspidalDensity
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof

/-! # Proof of norm-one approximation by classical cuspidal functions -/

universe u

set_option autoImplicit false

namespace Langlands.Global

/-- The norm-one restrictions of the specified classical cuspidal functions
of uniform moderate growth approximate each smooth cuspidal function of
uniform moderate growth in the quotient `L²` seminorm. -/
theorem adelicNormOneClassicalCuspidalDensity :
    AdelicNormOneClassicalCuspidalDensityStatement.{u} :=
  adelicNormOneClassicalCuspidalDensity_of_centerConjugation.{u}
    Langlands.Automorphic.GroupSchemeFunctions.adelicEnvelopingCenterConjugation.{u}

end Langlands.Global
