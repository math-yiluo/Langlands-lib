import Langlands.BaseChange.GenericSigmaEllipticDiscreteReduction
import Langlands.BaseChange.GenericSigmaNoninducedTemperedProof
import Langlands.BaseChange.SigmaInducedEllipticVanishingProof

/-!
# Generic σ-elliptic representations are σ-discrete, from local integrability

For a cyclic field extension `E/F` of nonarchimedean local fields of characteristic zero, the
module proves that `GenericSigmaEllipticDiscreteStatement` follows from
`TwistedCharacterLocalIntegrabilityStatement` alone (Clozel 1987, Theorem 1): the implication
`genericSigmaEllipticDiscreteReduction` is applied to the theorems
`sigmaInducedEllipticVanishing` and `genericSigmaNoninducedTempered`, which prove its other two
premises. The file does not prove `TwistedCharacterLocalIntegrabilityStatement`. See the paired
Markdown.
-/

namespace Langlands.BaseChange

universe u v uW

/-- `GenericSigmaEllipticDiscreteStatement` follows from the local integrability of twisted
characters at the same universe parameters (Henniart–Lemaire 2011, II.5.8, Lemme, and II.5.15,
Proposition 1; Arthur–Clozel 1989, Chapter 1, Lemma 2.11, with Clozel 1987, Theorem 1, as the
hypothesis). -/
def GenericSigmaEllipticDiscreteFromLocalIntegrabilityStatement : Prop :=
  TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
    GenericSigmaEllipticDiscreteStatement.{u, v, uW}

/-- Proof of `GenericSigmaEllipticDiscreteFromLocalIntegrabilityStatement`:
`genericSigmaEllipticDiscreteReduction` applied to the hypothesis and to the theorems
`sigmaInducedEllipticVanishing` and `genericSigmaNoninducedTempered`. -/
theorem genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability :
    GenericSigmaEllipticDiscreteFromLocalIntegrabilityStatement.{u, v, uW} :=
  fun hint => genericSigmaEllipticDiscreteReduction.{u, v, uW} hint
    sigmaInducedEllipticVanishing.{u, v, uW} genericSigmaNoninducedTempered.{u, v, uW}

end Langlands.BaseChange
