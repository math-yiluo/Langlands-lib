import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # The exponent ascent of Bernstein–Lapid, Corollary 6.4 -/

universe u

namespace Langlands.Global

/-- Corollary 6.4 of Bernstein–Lapid for the given family of cuspidal exponents. -/
theorem cuspidalExponentAscent : CuspidalExponentAscentStatement.{u} :=
  cuspidalExponentAscent_of_boundedness
    cuspidalExponentBoundedness parabolicCuspidalVanishing constantTermAutomorphy

end Langlands.Global
