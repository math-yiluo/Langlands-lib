import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction
import Langlands.BaseChange.SigmaStableSupercuspidalDescentReduction
import Langlands.BaseChange.CuspidalSigmaLiftExistenceProof
import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatching

/-!
# Matched cusp forms with nonzero twisted trace for a σ-stable supercuspidal

`twistedSupercuspidalCuspFormMatching` proves `TwistedSupercuspidalCuspFormMatchingStatement`
by combining supercuspidal descent with elliptic coefficient matching. The space of the
descended representation of `GL_n(F)` is taken in universe `uW`. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uW

/-- A σ-stable irreducible supercuspidal representation of `GL_n(E)` admits
concordant cusp forms with nonzero twisted trace. -/
theorem twistedSupercuspidalCuspFormMatching :
    TwistedSupercuspidalCuspFormMatchingStatement.{u, v, uW} :=
  twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching.{u, v, uW, uW}
    (sigmaStableSupercuspidalDescentReduction.{u, v, uW, uW}
      cuspidalSigmaLiftExistence.{u, v, uW, uW})
    supercuspidalCoefficientEllipticMatching.{u, v, uW, uW}

end Langlands.BaseChange
