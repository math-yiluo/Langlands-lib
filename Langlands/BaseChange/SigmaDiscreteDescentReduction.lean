import Langlands.BaseChange.RegularSigmaLiftUpgradeProof
import Langlands.BaseChange.SigmaDiscreteDescentStatement
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedCharacterRegularValues

/-!
# Descent of σ-discrete series from the regular descent

This module proves that `SigmaDiscreteRegularDescentStatement` implies
`SigmaDiscreteDescentStatement` at the same four universes. For a σ-discrete series `ρ` and an
intertwiner `A`, the regular descent gives an irreducible admissible square-integrable `π`
and a constant `c` with the trace identity on regularly supported concordant pairs
(`IsRegularSigmaLift`). `regularSigmaLiftUpgrade` turns it into `IsSigmaLift` for the same
`π`, `A` and `c`; each of its eight premises is discharged by a theorem of the Library. This is
the last step of Henniart–Lemaire (2011), II.6.17, and of Arthur–Clozel (1989), Chapter 1,
§6.3. See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- `SigmaDiscreteRegularDescentStatement` implies `SigmaDiscreteDescentStatement`, at the
universes `u` of the base field, `v` of the extension field, `uV` of the space of the
descended representation and `uW` of the space of the σ-discrete series. -/
def SigmaDiscreteDescentFromRegularDescentStatement.{u, v, uV, uW} : Prop :=
  SigmaDiscreteRegularDescentStatement.{u, v, uV, uW} →
    SigmaDiscreteDescentStatement.{u, v, uV, uW}

/-- The descent of σ-discrete series on regular test functions yields the descent of
σ-discrete series, with the same representation, intertwiner and constant
(Henniart–Lemaire 2011, II.6.17 with II.2.9 and II.6.13; Arthur–Clozel 1989, Chapter 1,
§6.3). -/
theorem sigmaDiscreteDescentFromRegularDescent.{u, v, uV, uW} :
    SigmaDiscreteDescentFromRegularDescentStatement.{u, v, uV, uW} := by
  intro hdesc F _ _ _ _ _ E _ _ _ _ _ σ l n hσ W _ _ ρ hρ hds A
  obtain ⟨V, _, _, π, hπ, c, hirr, hsq, hreg⟩ := hdesc F E σ l n hσ ρ hρ hds A
  refine ⟨V, _, _, π, hπ, c, hirr, hsq, ?_⟩
  have hint : ConcordantIntegrableIntegralEqualityStatement.{u, v} :=
    concordantIntegrableIntegralEquality
  exact regularSigmaLiftUpgrade twistedCharacterRegularValues twistedCharacterRegularValues
    regularTransfer
    (concordantIntegralEquality_of_integrable hint)
    (SigmaLiftCharacterIdentity.sigmaRegularOpen_of_cyclicNormLemma cyclicNormLemma)
    hint
    (characterLocalIntegrability_of_twisted twistedCharacterLocalIntegrability.{u, u, uV})
    twistedCharacterLocalIntegrability.{u, v, uW}
    F E σ l n hσ π hπ ρ hρ hirr hds.2.1 A c hreg

end Langlands.BaseChange
