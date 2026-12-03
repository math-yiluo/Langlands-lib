import Langlands.Global.Arithmetic.HenniartInducedGenerator
import Langlands.Global.Factors.RelativeWitnessedTwistRigidity
import Langlands.Automorphic.AssociatedFactorTCStatement
import Langlands.Automorphic.Unramified.NonsplitTwistStablePair

/-! # Witnessed induction and local determinant twists -/

noncomputable section

set_option autoImplicit false

universe uW uP

namespace Langlands.VirtualRepresentation.RelativeGlobal

open Langlands.Automorphic Langlands.ClassFieldTheory.Global Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality Langlands.Weil.Local
open RelativeWeilGroup ExactGrothendieckGroup LocalFactor.RankOne

section Witness

set_option maxHeartbeats 600000 in
/-- The supercuspidal presentation witnessing a self-twist can itself be used
as the automorphic realization in the associated pair. -/
private theorem continuousTwist_eq_of_localSelfTwist
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    {c : FundamentalClass.ClassFamily.{0}} (hc : IsArithmeticClassFamily c)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] [NumberField.IsTotallyComplex F]
    [CompactSpace (AdeleQuotient F)]
    (v : FinitePlace F) (A : FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c F L))
    (hirr : A.IsIrreducible) (hu : A.IsUnitary) {r : ℕ}
    (S : CuspidalOperatorRealization F r) (Q : CuspidalSpectralPresentation.{0, uP} S)
    (hQ : IsWeaklyAssociated A Q.spectralSystem)
    (hQi : (Q.localComponent v).IsIrreducible) (hQa : (Q.localComponent v).IsAdmissible)
    (w : FinitePlacesAbove L v) (ew : ReciprocityCandidate (towerPadicField v w.1))
    (ι : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F L)
    (hι : IsLocalRelativeWeilMap v w.1 ew ι)
    (ev : ReciprocityCandidate (padicField v))
    (hev : LocalClassField.GeometricWeilReciprocityRelation (padicField v)
      (padicField v).canonicalTopologicalData ev)
    (η : HeckeCharacter F) (hη : η.IsUnitary)
    (hTw : ((Q.localComponent v).heckeDeterminantTwist η).isoClass = (Q.localComponent v).isoClass) :
    let x := localExactClass F L c v A hQ.1 ι
    continuousTwist (LocalFactor.RankOne.weilCharacter (padicField v) ev
      (quasicharacterBase v (η.finiteComponent v))) x = x := by
  have hassoc : IsWeaklyAssociatedClass.{0, uW, uP} A S.isoClass :=
    (isWeaklyAssociatedClass_isoClass_iff A S).mpr ⟨Q, hQ⟩
  have hcent := hasUnitaryCentralCharacter_of_associatedCentralCharacter F L c hacc hc A S hassoc hu
  obtain ⟨B, σ, hσ, ⟨b⟩⟩ := hasi c hc F L A S hirr hu hcent hassoc Q v hQi hQa
  let d := WitnessedGenerator.ofUnitaryInduction F L c v A hirr hu S Q hQ w ew ι hι hQi hQa B σ hσ b
  exact relativeWitnessedTwistRigidity.{0, uW, uP} F L c hc v d η hη ev hev
    (quasicharacterBase v (η.finiteComponent v)) (fun _ => rfl) hTw

end Witness

private def inducedReciprocityExactClass {F D : Type} [Field F] [NumberField F]
    [Field D] [NumberField D] [Algebra F D]
    (v : FinitePlace F) (u : FinitePlace D) [u.asIdeal.LiesOver v.asIdeal]
    (ξ : HeckeCharacter D) (eu : ReciprocityCandidate (towerPadicField v u)) :
    LocalWeil.ContinuousExactGroup.{0, uW} (padicField v) :=
  continuousInduceAlong (completionWeilMap v u) (extensionWeilMap_isOpenEmbedding _ _ _)
    (characterClass.{0, uW} (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
      (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))

set_option maxHeartbeats 900000 in
/-- Non-stability of the exact Weil induction excludes a twist-stable local
supercuspidal component of every representative of the cuspidal class. -/
theorem no_stableSupercuspidalComponent_of_inducedWeil
    (hlrm : LocalRelativeWeilMapExistenceStatement.{0})
    (hlir : LocalInducedRestrictionStatement.{uW, 0})
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    {c : FundamentalClass.ClassFamily.{0}} (hc : IsArithmeticClassFamily c)
    {F D L : Type} [Field F] [NumberField F] [Field D] [NumberField D] [Field L]
    [NumberField L] [Algebra F D] [Algebra F L] [Algebra D L] [IsScalarTower F D L]
    [IsGalois F L] [NumberField.IsTotallyComplex F] [NumberField.IsCMField D]
    [CompactSpace (AdeleQuotient F)]
    (ξ : HeckeCharacter D) (hreg : Harris.IsRelativelyRegular F ξ)
    (hconj : Harris.IsConjugateInverse ξ) {r : ℕ}
    (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    (v : FinitePlace F) (u : FinitePlace D) [u.asIdeal.LiesOver v.asIdeal]
    [Subsingleton (FinitePlacesAbove D v)]
    (eu : ReciprocityCandidate (towerPadicField v u))
    (heu : LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
      (towerPadicField v u).canonicalTopologicalData eu)
    (ev : ReciprocityCandidate (padicField v))
    (hev : LocalClassField.GeometricWeilReciprocityRelation (padicField v)
      (padicField v).canonicalTopologicalData ev)
    (η : HeckeCharacter F) (hη : η.IsUnitary)
    (hne :
      let x := inducedReciprocityExactClass.{uW} v u ξ eu
      continuousTwist (LocalFactor.RankOne.weilCharacter (padicField v) ev
        (quasicharacterBase v (η.finiteComponent v))) x ≠ x) :
    ∀ S : CuspidalOperatorRealization F r, S.isoClass = π →
      ¬ S.HasTwistStableSupercuspidalComponent.{0, uP} η v := by
  intro S hS ⟨Q, hQ, hTw⟩
  obtain ⟨hQi, hQa, -⟩ := hQ
  obtain ⟨I, hI, hc'⟩ := hc
  have hc : IsArithmeticClassFamily c := ⟨I, hI, hc'⟩
  have h : FundamentalClass.Restriction c := hc'.2.1
  let A := inducedReciprocityRepresentation.{0, uW} c F D L h ξ
  have hπS : S.isoClass.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ := hS ▸ hπ
  have hassoc : IsWeaklyAssociatedClass.{0, uW, uP} A S.isoClass := weakInductionAssociation_of_local
    LocalClassField.geometricWeilReciprocityExistenceUniqueness hlrm hlir c hc h F D L S.isoClass ξ hπS
  have hQA := isWeaklyAssociated_of_isWeaklyAssociatedClass A S hassoc Q
  have hirr : A.IsIrreducible := inducedReciprocityRepresentation_isIrreducible.{0, uW}
    c F D L h ξ hreg
  have hu : A.IsUnitary :=
    inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse.{0, uW} c F D L h hconj
  let w := placeAbove L v
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  obtain ⟨ew, hew, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField v w.1) (towerPadicField v w.1).canonicalTopologicalData
  obtain ⟨ι, hι⟩ := hlrm I hI c hc' F L v w.1 ew hew
  have hloc : localExactClass F L c v A hQA.1 ι = inducedReciprocityExactClass.{uW} v u ξ eu := by
    have hl := continuousRestrict_inducedReciprocityRepresentation_class hlir h ξ w.1 ew ι hι u eu heu
    exact (restrict_ofRepresentation _ _ _ _ _).symm.trans hl
  have ht := continuousTwist_eq_of_localSelfTwist hacc hasi hc v A hirr hu S Q hQA hQi hQa
    w ew ι hι ev hev η hη hTw
  dsimp only at ht
  rw [hloc] at ht
  exact hne ht

end Langlands.VirtualRepresentation.RelativeGlobal
