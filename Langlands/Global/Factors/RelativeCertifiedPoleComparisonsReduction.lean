import Langlands.Global.Factors.RelativeWitnessedPoleOrder
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsStatement
import Langlands.Global.Factors.RelativePairLFactorWitnessed
import Langlands.VirtualRepresentation.Global.WitnessedLocalMapConjugacy
import Langlands.Automorphic.AssociatedUnitaryCentralCharacter
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.CuspidalContragredientPresentationExistenceProof
import Langlands.Automorphic.CuspidalContragredientLocalCompatibilityProof
import Langlands.Automorphic.Unramified.ContragredientAssociation
import Langlands.Representation.Classification.UnitarySupercuspidalInductionTempered
import Langlands.Weil.Representation.UnitaryProof

/-!
# Henniart's Lemme 2.8 for witnessed relative pairs, from Corollaire 2.3

For two witnessed generators `d`, `e` at a finite place `v`, Henniart's Corollaire 2.3
(`AssociatedTemperedFactorStatement`), applied to `(S_d, T_d)` and to `(S_e^∨, T_e^∨)`
with the actual cuspidal contragredient `T_e^∨`, identifies the arithmetic factor
`L(s, S_d ⊗ S_e^∨)` with the automorphic factor `L(s, Π_d × Π_e^∨)` for the canonical
component of the standard global additive character. The temperedness hypotheses of
Corollaire 2.3 hold because the local components of witnessed generators have unitary
supercuspidal support. Comparing the two pole formulas at `s = 0` gives
`⟨w_d, w_e⟩ = ⟨a_d, a_e⟩`, and then the certified pole comparisons hold for every
nontrivial additive character.
-/

noncomputable section

set_option autoImplicit false

universe uF uW uP uE

open Polynomial

namespace Langlands.Global.PoleComparison

open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.RelativeGlobal
open Langlands.Global.CompletionPadic Langlands.ClassFieldTheory.Global

variable (F E : Type uF) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)]
  (c : FundamentalClass.ClassFamily.{uF}) (v : FinitePlace F)

section Gram

local instance relativeCertifiedTemperedFieldTopology :
    TopologicalSpace (padicField v).Carrier :=
  (padicField v).canonicalTopologicalData.topology

local instance relativeCertifiedTemperedGLTopology (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

local instance relativeCertifiedTemperedGLTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopologicalGroup n

/-- Henniart (2000), Lemme 2.8, for witnessed relative pairs, from Corollaire 2.3: the
Weil and automorphic pairings of witnessed generators agree. -/
theorem witnessed_pairing_eq_of_temperedFactor
    (hc : RelativeWeilGroup.IsArithmeticClassFamily c)
    (hTemp : RelativeWeilGroup.AssociatedTemperedFactorStatement.{uF, uW, uP, uP, uE})
    (d e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    pairing d.weilElement e.weilElement = pairing d.automorphicElement e.automorphicElement := by
  have hTe : RelativeWeilGroup.HasUnitaryCentralCharacter e.cuspidal :=
    RelativeWeilGroup.hasUnitaryCentralCharacter_of_associatedCentralCharacter F E c
      RelativeWeilGroup.associatedCentralCharacter hc e.weil e.cuspidal e.associatedClass
      e.weil_unitary
  -- The actual cuspidal contragredient of `T_e`, a presentation, and association.
  obtain ⟨T', hdual, -⟩ :=
    Automorphic.cuspidalUnitaryContragredientExistence F e.rankIndex e.cuspidal hTe
  obtain ⟨P', hP'⟩ := Automorphic.cuspidalContragredientPresentationExistence.{uF, uP, uP}
    F e.rankIndex e.cuspidal T' hTe hdual e.presentation
  have hassoc : RelativeWeilGroup.IsWeaklyAssociated (FiniteRepresentation.dual e.weil)
      P'.spectralSystem :=
    RelativeWeilGroup.presentedContragredientAssociation.{uF, uW, uP, uP} c F E e.weil
      e.cuspidal T' e.presentation P' hdual e.associated
  have hassocC : RelativeWeilGroup.IsWeaklyAssociatedClass.{uF, uW, uP}
      (FiniteRepresentation.dual e.weil) T'.isoClass :=
    (RelativeWeilGroup.isWeaklyAssociatedClass_isoClass_iff _ T').mpr ⟨P', hassoc⟩
  obtain ⟨hI', hA'⟩ := hP' v
  -- The local component of the contragredient has the dual unitary support.
  obtain ⟨eq⟩ := Automorphic.cuspidalContragredientLocalCompatibility.{uF, uP, uP} F e.rankIndex
    e.cuspidal T' hdual e.presentation P' v e.local_irreducible e.local_admissible hI' hA'
  have hsupp : PadicSupercuspidal.IsUnitaryLatticeSupport (padicField v)
      ((P'.localComponent v).padicObject hI' hA').obj
      (PadicSupercuspidal.unitaryContragredientLatticeEquiv (padicField v)
        e.automorphicElement) :=
    (witnessedDualObject_support F E c v e).of_iso
      (SmoothRep.mkIso (A := ((P'.localComponent v).padicObject hI' hA').obj)
        (B := (witnessedDualObject F E c v e).obj) eq).symm
  -- Both local components are tempered.
  have ht' : PadicField.TopologicalData.IsTempered (padicField v).canonicalTopologicalData
      ((P'.localComponent v).padicObject hI' hA').obj.representation := by
    obtain ⟨B, σ, hσ, ⟨eσ⟩⟩ := PadicSupercuspidal.exists_equiv_unitarizableSupercuspidalProduct
      e.rankIndex.succ_pos hsupp
    exact Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct
      (padicField v) e.rankIndex.succ_pos B σ hσ _ eσ
  -- Corollaire 2.3 at the canonical component of the standard global character.
  let ψG := HeckeFunctionalEquation.standardGlobalAdditiveCharacter F
  have hdiag := HeckeFunctionalEquation.standardGlobalAdditiveCharacter_diagonal F
  let ψv := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  have hψv : RelativeWeilGroup.IsCanonicalFiniteAdditiveComponent ψG v ψv :=
    HeckeFunctionalEquation.isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent
      F v
  have hm := hTemp c hc F E ψG hdiag d.weil (FiniteRepresentation.dual e.weil) d.cuspidal T'
    d.associatedClass hassocC d.presentation P' v d.local_irreducible d.local_admissible hI' hA'
    (witnessed_isTempered F E c v d) ht' d.placeOver d.reciprocity d.localMap d.localMap_spec
    (RelativeWeilGroup.localComponent_isUnitary d.localMap d.weil_unitary)
    (RelativeWeilGroup.localComponent_isUnitary d.localMap
      (FiniteRepresentation.isUnitary_dual _ e.weil_unitary)) ψv hψv
  let νv := Correspondence.localSelfDualHaar (padicField v) ψv
  have hνv : Correspondence.IsSelfDualMeasure (padicField v) ψv νv :=
    Correspondence.isSelfDual_localSelfDualHaar (padicField v) ψv
  obtain ⟨P, hP, hPL⟩ := hm.1.2 νv hνv
  -- Move the second local map to the one carried by `e`.
  obtain ⟨g, hg⟩ := WitnessedGenerator.exists_conj_localMap F E c v d e
  rw [← localPairClass_eq_of_conj (FiniteRepresentation.dual e.weil) d.localMap e.localMap g hg,
    witnessed_arithmeticPairLFactor] at hPL
  -- The arithmetic order.
  have h1 := orderAtOneInt_unitaryPairLFactor (padicField v) d.weilElement
    (LocalWeil.unitaryDualLatticeEquiv (padicField v) e.weilElement)
  rw [hPL, orderAtOneInt_inv_algebraMap hP.ne_zero,
    LocalWeil.unitaryDualLatticeEquiv_apply_apply] at h1
  -- The automorphic order.
  have h2 := PadicSupercuspidal.rootMultiplicity_one_of_isAutomorphicPairLPolynomial hνv
    (witnessedLocalObject F E c v d) ((P'.localComponent v).padicObject hI' hA')
    d.automorphic_support hsupp hP
  rw [PadicSupercuspidal.unitaryContragredientLatticeEquiv_apply_apply] at h2
  change -(P.rootMultiplicity 1 : ℤ) =
    -(LocalWeil.unitaryPairing (padicField v) d.weilElement e.weilElement) at h1
  change (P.rootMultiplicity 1 : ℤ) =
    PadicSupercuspidal.unitaryPairing (padicField v) d.automorphicElement
      e.automorphicElement at h2
  change LocalWeil.unitaryPairing (padicField v) d.weilElement e.weilElement =
    PadicSupercuspidal.unitaryPairing (padicField v) d.automorphicElement e.automorphicElement
  omega

end Gram

/-- Henniart (2000), Corollaire 2.3 and Lemme 2.8 for witnessed relative pairs:
Corollaire 2.3 implies the certified pole comparisons. -/
theorem relativeCertifiedPoleComparisons_of_temperedFactor
    (hTemp : RelativeWeilGroup.AssociatedTemperedFactorStatement.{uF, uW, uP, uP, uE}) :
    RelativeCertifiedPoleComparisonsStatement.{uF, uW, uP} := by
  intro F E _ _ _ _ _ _ _ c hc v ψ
  exact relativeCertifiedPoleComparisons_of_pairing_eq F E c v ψ
    (witnessed_pairing_eq_of_temperedFactor F E c v hc hTemp)

end Langlands.Global.PoleComparison
