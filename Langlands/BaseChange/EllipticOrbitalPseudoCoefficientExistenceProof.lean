import Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.EllipticCoefficientTraceProof
import Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionProof

/-!
# Pseudo-coefficients with known elliptic orbital integrals

`ellipticOrbitalPseudoCoefficientExistence` proves
`EllipticOrbitalPseudoCoefficientExistenceStatement`: every irreducible admissible
square-integrable representation of `GL_n(F)` has a pseudo-coefficient whose central-average
orbital integrals at a regular elliptic element `γ` are the complex conjugates of the character
values times a positive factor. The factor is the inverse of the mass of the compact quotient of
the centralizer of `γ` by the centre, for the measures induced by the chosen Haar measures; it
depends on `γ` and these measures, not on the test function. The proof inserts the proved
`ellipticCoefficientTrace` and `ellipticSupportedOrbitalCharacterExpansion` into
`ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion`. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u uV

/-- **Existence of a pseudo-coefficient with known elliptic orbital integrals**
(Henniart–Lemaire 2011, II.5.13 and II.5.14, Proposition 2; Kazhdan 1986, Theorem K for the
compact-centre analogue). -/
theorem ellipticOrbitalPseudoCoefficientExistence :
    EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV} :=
  ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion
    ellipticCoefficientTrace.{u, uV} ellipticSupportedOrbitalCharacterExpansion.{u, uV}

end Langlands.BaseChange
