import Langlands.BaseChange.PseudoCoefficientExistenceOfTwisted
import Langlands.BaseChange.TwistedPseudoCoefficientExistenceProof

/-!
# Existence of pseudo-coefficients of square-integrable representations of `GL_n(F)`

Proof of `Langlands.BaseChange.PseudoCoefficientExistenceStatement` (Kazhdan 1986, Theorem
K(a), in the fixed central character form of Henniart–Lemaire 2011, II.5.13, Proposition, for
`E = F` and `σ = 1`): the twisted existence theorem `twistedPseudoCoefficientExistence`, used
at `E = F`, `σ = 1`, `l = 1`, through the reduction `pseudoCoefficientExistenceOfTwisted`.
See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u uV

/-- Pseudo-coefficients exist for every irreducible admissible square-integrable representation
of `GL_n(F)` over a nonarchimedean local field `F` of characteristic zero, for its central
character and every Haar measure on `GL_n(F)`. -/
theorem pseudoCoefficientExistence : PseudoCoefficientExistenceStatement.{u, uV} :=
  pseudoCoefficientExistenceOfTwisted.{u, uV} twistedPseudoCoefficientExistence.{u, u, uV}

end Langlands.BaseChange
