import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerSpacedReductionStatement
import Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerSpacedProof
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Factors.RelativePolePairingProof

/-! # Henniart's candidate from spaced induction on a common CM base -/

namespace Langlands.Henniart

universe uK uW uP uE uQ

open Global ClassFieldTheory.Global Global.PoleComparison

/-- The totally complex globalization from spaced Proposition 4.8 supplies the domain
of a candidate obtained from the relative pole pairing. -/
theorem candidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormation :
    CandidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormationStatement.{
      uK, uW, uP, uE, uQ} := by
  intro hHarris hasi hlcf hpole hcomp p _ K Q _ _ q
  choose I hI using hlcf
  have hI' : ∀ (p : ℕ) [Fact p.Prime],
      (I p).RelativeClassFormation ∧ (I p).ArithmeticNormalization :=
    fun p _ => ⟨(hI p).2.1, (hI p).1⟩
  obtain ⟨c, hc, -⟩ := globalFundamentalClassStatement.{0}.2 I hI'
  have hcar : RelativeWeilGroup.IsArithmeticClassFamily c := ⟨I, hI', hc⟩
  obtain ⟨F, E, _, _, hTC, _, _, _, _, v, h, f, hcov⟩ :=
    henniartGlobalizationExactStabilizerSpacedTC_of_inputs.{uK, uQ, uW, uP}
      harrisDatumCharacterRealizationExactStabilizerSpaced LocalClassField.commonClosureReciprocityExistence
      RelativeWeilGroup.localInducedRestriction RelativeWeilGroup.associatedCentralCharacter
      hasi RelativeWeilGroup.localTransferReciprocity hHarris c hcar p K q
  let _ : NumberField.IsTotallyComplex F := hTC
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let ψ := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  have hpc := hpole F E c hcar v ψ
  obtain ⟨-, -, T, hT, -⟩ := relativePolePairing.{0, uW, uP} F E c hcar v ψ hpc
  refine ⟨_, _, henniartCompositeMap F E c v h K f T, ?_,
    hcomp F E c hcar v ψ hpc T hT p h K f⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcov x hx
  exact ⟨y, hy, (continuousRestrict_completionWeilTransport_eq_iff v h K f y x).mp hxy⟩

/-- The general induction, pole-comparison and composite-map hypotheses apply to the
common CM base of even real degree given by the spaced globalization. -/
theorem candidateExistenceExactStabilizerSpacedReduction :
    CandidateExistenceExactStabilizerSpacedReductionStatement.{uK, uW, uP, uE, uQ} := by
  intro hHarris hasi hlcf hpole hcomp p _ K Q _ _ q
  choose I hI using hlcf
  have hI' : ∀ (p : ℕ) [Fact p.Prime],
      (I p).RelativeClassFormation ∧ (I p).ArithmeticNormalization :=
    fun p _ => ⟨(hI p).2.1, (hI p).1⟩
  obtain ⟨c, hc, -⟩ := globalFundamentalClassStatement.{0}.2 I hI'
  have hcar : RelativeWeilGroup.IsArithmeticClassFamily c := ⟨I, hI', hc⟩
  obtain ⟨F, E, _, _, _, _, _, _, v, h, f, hcov⟩ :=
    henniartGlobalizationExactStabilizerSpacedReduction.{uK, uQ, uW, uP}
      LocalClassField.commonClosureReciprocityExistence
      RelativeWeilGroup.localInducedRestriction
      RelativeWeilGroup.associatedCentralCharacter hasi
      RelativeWeilGroup.localTransferReciprocity hHarris c hcar p K q
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let ψ := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  have hpc := hpole F E c hcar v ψ
  obtain ⟨-, -, T, hT, -⟩ := relativePolePairing.{0, uW, uP} F E c hcar v ψ hpc
  refine ⟨_, _, henniartCompositeMap F E c v h K f T, ?_,
    hcomp F E c hcar v ψ hpc T hT p h K f⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcov x hx
  exact ⟨y, hy, (continuousRestrict_completionWeilTransport_eq_iff v h K f y x).mp hxy⟩

end Langlands.Henniart
