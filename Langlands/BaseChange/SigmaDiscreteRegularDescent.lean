import Langlands.BaseChange.SigmaDiscreteRegularDescentReductionProof
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationProof
import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityProof
import Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTest
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.RegularSigmaLiftSquareIntegrableReduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Descent of σ-discrete series of `GL_n` on regular test functions

This module proves `SigmaDiscreteRegularDescentStatement` at all of its universe parameters
`{u, v, uV, uW}`, as the theorem `sigmaDiscreteRegularDescent`. The proof applies the reduction
`sigmaDiscreteRegularDescentReduction` to the twisted globalization of σ-discrete series, the
descent with a trace identity of σ-stable cusps, and the square-integrability of a generic
unitarizable regular σ-descent. The last of these is assembled here from the σ-elliptic twisted
pseudo-coefficients. This is the global argument of Henniart–Lemaire (2011), II.6.16–II.6.17,
printed pp. 131–132, and Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 54–57. See the
paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- **Descent of σ-discrete series on regular test functions** (Henniart–Lemaire II.6.16–II.6.17;
Arthur–Clozel I, §6.3(b)). Let `F` be a nonarchimedean local field of characteristic zero and
`E/F` a cyclic field extension with generator `σ`. Every σ-discrete series `ρ` of `GL_n(E)`,
with an intertwiner `A` of `ρ` and its σ-conjugate, is the regular σ-lift of an irreducible
admissible square-integrable representation of `GL_n(F)`, for some nonzero constant. -/
theorem sigmaDiscreteRegularDescent : SigmaDiscreteRegularDescentStatement.{u, v, uV, uW} :=
  -- Twisted traces of σ-discrete series are detected on the σ-elliptic set
  -- (Henniart–Lemaire II.5.14, Corollaire 2; Arthur–Clozel I, Lemma 2.12 (i)).
  have hNonvanishing : SigmaDiscreteEllipticNonvanishingStatement.{0, 0, uW} :=
    sigmaDiscreteEllipticNonvanishingReduction sigmaDiscreteEllipticOrbitalTest
      twistedCharacterLocalIntegrability
  -- A generic unitarizable regular σ-descent of a σ-discrete series is square-integrable
  -- (Henniart–Lemaire II.4.8; Arthur–Clozel I, Lemmas 2.11–2.12).
  have hSquareIntegrable : RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW} :=
    regularSigmaLiftSquareIntegrableFromEllipticNonvanishing hNonvanishing
  sigmaDiscreteRegularDescentReduction TraceFormula.sigmaDiscreteTwistedGlobalization
    TraceFormula.cyclicStableCuspidalDescentTraceIdentity hSquareIntegrable

end Langlands.BaseChange
