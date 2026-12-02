import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTest
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Twisted characters of σ-discrete series are detected on the σ-elliptic set

For a cyclic field extension `E/F` of nonarchimedean local fields of characteristic zero with
generator `σ`, the module proves `SigmaDiscreteEllipticNonvanishingStatement`: the twisted
trace `φ ↦ tr(τ(φ) ∘ A)` of a σ-discrete series `τ` of `GL_{r+1}(E)` is nonzero on some
Schwartz–Bruhat function supported in the σ-elliptic set (Henniart–Lemaire 2011, II.5.14,
Corollaire 2; Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (i)). See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- **σ-discrete series are σ-elliptic** (Henniart–Lemaire 2011, II.5.14, Corollaire 2;
Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (i)). For a σ-discrete series `τ` of `GL_{r+1}(E)`,
an isomorphism `A` of `τ` onto `τ^σ` and a Haar measure `μ`, some Schwartz–Bruhat function
supported in the σ-elliptic set has `tr(τ(φ) ∘ A) ≠ 0`. The proof applies
`sigmaDiscreteEllipticNonvanishingReduction` to the existence of σ-elliptic orbital test
functions (`sigmaDiscreteEllipticOrbitalTest`) and to the local integrability of twisted
characters (`twistedCharacterLocalIntegrability`). -/
theorem sigmaDiscreteEllipticNonvanishing.{u, v, uW} :
    SigmaDiscreteEllipticNonvanishingStatement.{u, v, uW} :=
  sigmaDiscreteEllipticNonvanishingReduction sigmaDiscreteEllipticOrbitalTest
    twistedCharacterLocalIntegrability

end Langlands.BaseChange
