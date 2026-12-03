import Langlands.BaseChange.SigmaDiscreteDescentReduction
import Langlands.BaseChange.SigmaDiscreteRegularDescent

/-!
# Descent of σ-discrete series of `GL_n`

Regular descent gives an irreducible admissible square-integrable representation of `GL_n(F)`.
The regular-to-full reduction extends its trace identity to all concordant pairs. See
Henniart–Lemaire (2011), II.4.6, Théorème (2), and Arthur–Clozel (1989), Chapter 1,
Theorem 6.2 (b) in the σ-discrete case.
-/

namespace Langlands.BaseChange

/-- Every σ-discrete series over a cyclic extension of a characteristic-zero nonarchimedean
local field is a σ-lift of an irreducible admissible square-integrable representation, for the
given intertwiner and some nonzero scalar. -/
theorem sigmaDiscreteDescent.{u, v, uV, uW} : SigmaDiscreteDescentStatement.{u, v, uV, uW} :=
  sigmaDiscreteDescentFromRegularDescent sigmaDiscreteRegularDescent

end Langlands.BaseChange
