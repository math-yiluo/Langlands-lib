import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.TwistedTracePaleyWiener

/-!
# Existence of σ-elliptic twisted pseudo-coefficients

The module proves `TwistedCuspidalPseudoCoefficientExistenceStatement` for `GL_n(E)` with
`n > 0` and `E/F` a cyclic extension of nonarchimedean local fields of characteristic zero.
One compactly supported twisted pseudo-coefficient gives the vanishing for the specified
properly induced traces and regular nonelliptic orbital integrals, and has nonzero orbital
integrals on a nonempty open set of σ-elliptic elements (Henniart–Lemaire 2011, II.5.13–II.5.14,
and Arthur–Clozel 1989, Chapter 1, Corollary 2.10 and Lemma 2.12).

See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uW

/-- Existence of σ-elliptic twisted pseudo-coefficients of σ-discrete series, by applying the
reduction to twisted trace Paley–Wiener, proper-induction orbital vanishing and twisted
character local integrability. -/
theorem twistedCuspidalPseudoCoefficientExistence :
    TwistedCuspidalPseudoCoefficientExistenceStatement.{u, v, uW} :=
  twistedCuspidalPseudoCoefficientExistenceReduction.{u, v, uW}
    twistedTracePaleyWiener.{u, v, uW}
    properInducedVanishingOrbital.{u, v, uW}
    twistedCharacterLocalIntegrability.{u, v, uW}

end Langlands.BaseChange
