import Langlands.BaseChange.GenericSigmaEllipticDiscreteFromLocalIntegrability
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Generic σ-elliptic representations are σ-discrete series

For a cyclic field extension `E/F` of nonarchimedean local fields of characteristic zero, the
module proves `GenericSigmaEllipticDiscreteStatement` at its universe parameters `u`, `v` and
`uW`: a generic σ-stable admissible representation of `GL_{r+1}(E)` with unitary central
character whose twisted distribution character is nonzero on some test function with
σ-orbital integrals vanishing off the σ-elliptic set is a σ-discrete series representation
(Henniart–Lemaire 2011, II.5.8, Lemme, and II.5.15, Proposition 1; Arthur–Clozel 1989,
Chapter 1, Lemma 2.11). The implication
`genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability` is applied to the local
integrability of twisted characters, `twistedCharacterLocalIntegrability` (Clozel 1987,
Theorem 1). See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uW

/-- **Generic σ-elliptic representations are σ-discrete series** (Henniart–Lemaire 2011,
II.5.8, Lemme, and II.5.15, Proposition 1; Arthur–Clozel 1989, Chapter 1, Lemma 2.11). Let
`E/F` be a cyclic field extension of nonarchimedean local fields of characteristic zero with
generator `σ`. A generic admissible representation `τ` of `GL_{r+1}(E)` with unitary central
character and an isomorphism `A` of `τ` onto `τ^σ`, such that `tr(τ(φ) ∘ A) ≠ 0` for some
Schwartz–Bruhat function `φ` whose σ-orbital integrals vanish off the σ-elliptic set, is a
σ-discrete series representation. -/
theorem genericSigmaEllipticDiscrete :
    GenericSigmaEllipticDiscreteStatement.{u, v, uW} :=
  genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability.{u, v, uW}
    twistedCharacterLocalIntegrability.{u, v, uW}

end Langlands.BaseChange
