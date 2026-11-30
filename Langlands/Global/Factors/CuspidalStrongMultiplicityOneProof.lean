import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalStrongMultiplicityOnePoleReduction

/-!
# Strong multiplicity one for actual cuspidal realizations of `GL_(r+1)`

Getz–Hahn (2024), Theorem 11.7.2. The proof applies the reduction
`cuspidalStrongMultiplicityOne_of_pairPole` to the completed pair pole theorem
`CuspidalPairPoles.cuspidalPairPole` (Getz–Hahn, Theorem 11.7.1). See the paired
Markdown for the route and the sources.
-/

universe u uQ

namespace Langlands.Global

/-- **Strong multiplicity one** (Getz–Hahn 2024, Theorem 11.7.2). If the finite local
components of spectral presentations of two actual cuspidal realizations of `GL_(r+1)`
have the same classes outside a finite set of finite places, the two realizations have
the same full operator class. -/
theorem cuspidalStrongMultiplicityOne : CuspidalStrongMultiplicityOneStatement.{u, uQ} :=
  cuspidalStrongMultiplicityOne_of_pairPole CuspidalPairPoles.cuspidalPairPole

end Langlands.Global
