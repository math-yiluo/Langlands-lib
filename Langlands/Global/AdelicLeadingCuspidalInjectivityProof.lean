import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicParabolicCuspidalVanishingProof

/-! # Injectivity of leading cuspidal components -/

universe u

namespace Langlands.Global

/-- The injectivity assertion of Bernstein–Lapid, Theorem 6.3, over number fields.
For the standard parabolic and compact data in `LeadingCuspidalInjectivityStatement`,
global adelic automorphic functions with a common family of leading cuspidal components agree. -/
theorem leadingCuspidalInjectivity : LeadingCuspidalInjectivityStatement.{u} :=
  leadingCuspidalInjectivityReduction parabolicCuspidalVanishing
    (cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness
      parabolicCuspidalVanishing constantTermAutomorphy)

end Langlands.Global
