import Langlands.Correspondence.Laumon.CurvePerverseLissityReduction
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.PunctualFreeSpecialization

/-!
# Laumon's lissity criterion for perverse sheaves on a curve

Laumon 1987, Lemme (2.2.1.1), p. 155. This module proves `CurvePerverseLissityStatement`: for a
bounded constructible complex `K` on a smooth curve over a finite field whose Weil realization is
perverse and a closed point `z`, `a_z(K) ≤ r(K) - r_z(K) ≤ 0`, and the vanishing of the stalk of
`𝓗⁰K` at `z` together with lissity of `𝓗⁻¹K` near `z`, `a_z(K) = 0`, `r_z(K) = r(K)` and
lissity of `K` at `z` are equivalent.

The module `Langlands.Correspondence.Laumon.CurvePerverseLissityReduction` proves the statement
from `LocalTermsStatement`, `ClosedStalkVanishingStatement` and
`PunctualFreeSpecializationStatement` (`curvePerverseLissityStatement_of_inputs`); these are
proved by `localTermsStatement`, `closedStalkVanishing` and `punctualFreeSpecialization`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Lissity of a shifted perverse sheaf on a curve** (Laumon 1987, Lemme (2.2.1.1), p. 155).
`CurvePerverseLissityStatement` holds. -/
theorem curvePerverseLissity : CurvePerverseLissityStatement.{u} :=
  curvePerverseLissityStatement_of_inputs localTermsStatement closedStalkVanishing
    punctualFreeSpecialization

end Langlands.Henniart.Laumon
