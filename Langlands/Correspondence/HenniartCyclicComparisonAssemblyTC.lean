import Langlands.Automorphic.InducedReciprocityLocalClass
import Langlands.Automorphic.InducedReciprocityIrreducible
import Langlands.Automorphic.InducedReciprocityUnitary
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapExistenceProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof
import Langlands.Correspondence.HenniartCandidateCarrierTransport
import Langlands.Correspondence.HenniartCandidatePairLinearComparison
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferStatement
import Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC
import Langlands.Global.Factors.HenniartCompositeFactorWeil

/-!
# The comparison submodule on a monomial generator

A regular Hecke character with a cuspidal weak induction yields a witnessed
monomial generator. Constituentwise cyclic transfer and the two local comparison
identities place its exact class in the image of the comparison submodule for
the two candidate maps. A modulus-one unramified correction preserves this
membership. Over a single base, twisting the witnessed generator gives the
corresponding exact class in the generated Weil image.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uP uV

namespace Langlands.Henniart.Numerical

open Global Global.CompletionPadic Global.AdelicFunctoriality Global.PoleComparison
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open VirtualRepresentation VirtualRepresentation.RelativeGlobal ExactGrothendieckGroup
open Weil.Local Automorphic Correspondence

private theorem completionWeilTransport_unramifiedCharacter
    {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (f : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier) (z : ℂˣ) :
    (localUnramifiedCharacter (padicField v) z).comp (completionWeilTransport v hp K f) =
      localUnramifiedCharacter K z := by
  subst hp
  let := (padicFieldAt v rfl).algebra
  apply ContinuousMonoidHom.ext
  intro x
  change z ^ localDegreeInt (padicFieldAt v rfl)
      (extensionWeilEquiv (padicFieldAt v rfl) K f.symm x) = z ^ localDegreeInt K x
  exact congrArg (fun n : ℤ => z ^ n)
    (localDegreeInt_extensionWeilEquiv (padicFieldAt v rfl) K f.symm x)

private theorem carrierPostcompose_henniartCompositeMap_witnessed
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] [CompactSpace (AdeleQuotient F)]
    {c : FundamentalClass.ClassFamily.{0}} {v : FinitePlace F}
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (f : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    {T : weilImage.{0, uW, uP} F L c v ≃ₗ[ℤ] automorphicImage.{0, uW, uP} F L c v}
    (hT : RelativeGeneratedPositiveIsometry F L c v T) (d : WitnessedGenerator F L c v) :
    let x := (completionWeilLatticeEquiv v hp K f).submoduleMap _
      ⟨d.weilElement, witnessed_weil_mem d⟩
    (LatticeMap.carrierPostcompose.{uK, uW, 0, uV} K
        (henniartCompositeMap F L c v hp K f T) x : PadicSupercuspidal.UnitaryLattice K) =
      PadicSupercuspidal.carrierUnitaryLatticeEquiv.{uK, 0, uV} K
        (completionSupercuspidalLatticeEquiv v hp K f d.automorphicElement) := by
  dsimp only
  rw [LatticeMap.carrierPostcompose_apply]
  have heq := henniartCompositeMap_apply F L c v hp K f T ⟨d.weilElement, witnessed_weil_mem d⟩
  rw [hT.1 d] at heq
  exact congrArg (PadicSupercuspidal.carrierUnitaryLatticeEquiv.{uK, 0, uV} K) heq

section Monomial

variable {F E D L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field D] [NumberField D] [Field L] [NumberField L]
  [NumberField.IsCMField F] [NumberField.IsCMField E] [NumberField.IsCMField D]
  [Algebra F E] [Algebra F D] [Algebra F L] [Algebra E L] [Algebra D L]
  [IsScalarTower F E L] [IsScalarTower F D L] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
  [IsGalois F L] [IsGalois E L] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {c : FundamentalClass.ClassFamily.{0}} {v : FinitePlace F} {w : FinitePlacesAbove E v}

set_option maxHeartbeats 2000000 in
/-- The corrected local class of a monomial induction is the exact realization
of a member of the comparison submodule of the two transported composites. -/
theorem exists_candidatePairCompatibleSubmodule_inducedTC
    (hlTower : LocalRelativeWeilMapTowerStatement.{0})
    (hlir : LocalInducedRestrictionStatement.{uW, 0})
    (hcalip : CuspidalAllLocalIrreduciblePresentationExistenceStatement.{0, uP})
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hstrong : Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP})
    (hmonomial : HenniartMonomialCyclicTransferStatement.{uW, uP})
    (hc : IsArithmeticClassFamily c) (hRestr : FundamentalClass.Restriction c)
    {p : ℕ} [Fact p.Prime] (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S)
    (hCh : ∀ σ : S.Gal, σ ≠ 1 → BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ)
    (hTw : IsUnramifiedTwistEquivariant S Ch) (hdegree : Module.finrank F E = S.degree)
    (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (t : FinitePlacesAbove L v) [t.1.asIdeal.LiesOver w.1.asIdeal]
    (rec : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v t.1))
    (ι : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F L)
    (hι : IsLocalRelativeWeilMap v t.1 rec ι)
    (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (αF : letI := (padicFieldAt v hpF).algebra
      S.base.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
    (αE : letI := (padicFieldAt w.1 hpE).algebra
      S.top.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier)
    (hα : ∀ x : S.base.Carrier,
      αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x))
    (TF : weilImage.{0, uW, uP} F L c v ≃ₗ[ℤ] automorphicImage.{0, uW, uP} F L c v)
    (TE : weilImage.{0, uW, uP} E L c w.1 ≃ₗ[ℤ] automorphicImage.{0, uW, uP} E L c w.1)
    (hTF : RelativeGeneratedPositiveIsometry F L c v TF)
    (hTE : RelativeGeneratedPositiveIsometry E L c w.1 TE)
    (u : FinitePlace D) [u.asIdeal.LiesOver v.asIdeal] [Subsingleton (FinitePlacesAbove D v)]
    (ξ : HeckeCharacter D) (hreg : Harris.IsRelativelyRegular F ξ)
    (hconj : Harris.IsConjugateInverse ξ) {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u))
    (heu : LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
      (towerPadicField v u).canonicalTopologicalData eu)
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    let ΦF := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.base
      (henniartCompositeMap F L c v hpF S.base αF TF)
    let ΦE := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.top
      (henniartCompositeMap E L c w.1 hpE S.top αE TE)
    LatticeMap.OperationProperties S.base ΦF → LatticeMap.OperationProperties S.top ΦE →
    ∃ x ∈ candidatePairCompatibleSubmodule S Ch ΦF ΦE,
      LocalWeil.realizeExact S.base (LocalWeil.includeUnitary S.base x.val) =
        continuousRestrict (completionWeilTransport v hpF S.base αF)
          (continuousTwist (localUnramifiedCharacter (padicField v) z)
            (continuousInduceAlong (completionWeilMap v u)
              (extensionWeilMap_isOpenEmbedding _ _ _)
              (characterClass.{0, uW}
                (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
                  (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u)))))) := by
  dsimp only
  intro hΦF hΦE
  let ΦF := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.base
    (henniartCompositeMap F L c v hpF S.base αF TF)
  let ΦE := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.top
    (henniartCompositeMap E L c w.1 hpE S.top αE TE)
  let A := inducedReciprocityRepresentation.{0, uW} c F D L hRestr ξ
  have hprime : (Module.finrank F E).Prime := by
    rw [hdegree]
    let := S.algebra
    let := S.isGalois
    have := extensionAlgebra_finiteDimensional S.base S.top S.embedding
    change (Module.finrank S.base.Carrier S.top.Carrier).Prime
    rw [← IsGalois.card_aut_eq_finrank]
    exact S.card_prime
  obtain ⟨k, πE, B, hB, hSum, hDE, hBC⟩ := hmonomial c hc hRestr F E D L hprime ξ r π hreg hconj hπ
  have hAirr : A.IsIrreducible := inducedReciprocityRepresentation_isIrreducible c F D L hRestr ξ hreg
  have hAu : A.IsUnitary := inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse
    c F D L hRestr hconj
  have hassoc : IsWeaklyAssociatedClass.{0, uW, uP} A π :=
    weakInductionAssociation_of_local LocalClassField.geometricWeilReciprocityExistenceUniqueness
      localRelativeWeilMapExistence hlir c hc hRestr F D L π ξ hπ
  obtain ⟨hA, dF, dE, hdF, hW, hAut⟩ := exists_witnessedGenerators_cyclicComparisonTC
    hlTower hcalip hacc hasi hstrong hc hRestr S Ch hCh hdegree v w hw t rec ι hι hpF hpE αF αE hα
    A hAirr hAu π hassoc πE B hB hSum hDE hBC
  let x := (completionWeilLatticeEquiv v hpF S.base αF).submoduleMap _
    ⟨dF.weilElement, witnessed_weil_mem dF⟩
  let y (i : Fin k) := (completionWeilLatticeEquiv w.1 hpE S.top αE).submoduleMap _
    ⟨(dE i).weilElement, witnessed_weil_mem (dE i)⟩
  have hx : x ∈ candidatePairCompatibleSubmodule S Ch ΦF ΦE := by
    refine ⟨∑ i, y i, ?_, ?_⟩
    · simpa only [x, y, Submodule.coe_sum, map_sum, LinearEquiv.submoduleMap_apply,
        LinearMap.comp_apply] using hW
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, map_sum]
      change cyclicBaseChangeLatticeMap S Ch (PadicSupercuspidal.includeUnitary S.base (ΦF x)) =
        ∑ i, PadicSupercuspidal.includeUnitary S.top (ΦE (y i))
      simp only [ΦF, ΦE, x, y, carrierPostcompose_henniartCompositeMap_witnessed _ _ _ hTF,
        carrierPostcompose_henniartCompositeMap_witnessed _ _ _ hTE]
      exact hAut
  have hLocal := continuousRestrict_inducedReciprocityRepresentation_class hlir hRestr ξ
    t.1 rec ι hι u eu heu
  have hClass := (restrict_ofRepresentation _ _ _ _ _).symm.trans hLocal
  have hExact : LocalWeil.realizeExact (padicField v) (LocalWeil.includeUnitary (padicField v)
      dF.weilElement) = _ := hdF.trans hClass
  obtain ⟨x', hx', hTwist⟩ := exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist
    S Ch ΦF ΦE hTw hΦF hΦE x hx z hz
  refine ⟨x', hx', ?_⟩
  have hExactTwist :
      LocalWeil.realizeExact S.base (LocalWeil.includeUnitary S.base
        (LocalWeil.unitaryUnramifiedTwistLatticeEquiv S.base z hz x.val)) =
      continuousTwist (localUnramifiedCharacter S.base z)
        (LocalWeil.realizeExact S.base (LocalWeil.includeUnitary S.base x.val)) :=
    Weil.ExactExpansion.unitaryTwist rfl _ _
  rw [hTwist, hExactTwist, continuousRestrict_continuousTwist,
    completionWeilTransport_unramifiedCharacter]
  congr 1
  rw [← hExact]
  exact ((continuousRestrict_completionWeilTransport_eq_iff v hpF S.base αF dF.weilElement
    x.val).mpr rfl).symm

end Monomial

/-- A corrected monomial induction belongs to the Weil image over its own
distinguished completion. -/
theorem exists_weilImage_realizeExact_monomialTC
    {F D L : Type} [Field F] [NumberField F] [Field D] [NumberField D]
    [Field L] [NumberField L] [NumberField.IsCMField F] [NumberField.IsCMField D]
    [Algebra F D] [Algebra F L] [Algebra D L] [IsScalarTower F D L]
    [IsGalois F L] [CompactSpace (AdeleQuotient F)]
    (hlir : LocalInducedRestrictionStatement.{uW, 0})
    (hcalip : CuspidalAllLocalIrreduciblePresentationExistenceStatement.{0, uP})
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    {c : FundamentalClass.ClassFamily.{0}} (hc : IsArithmeticClassFamily c)
    (v : FinitePlace F) (u : FinitePlace D) [u.asIdeal.LiesOver v.asIdeal]
    [Subsingleton (FinitePlacesAbove D v)]
    (ξ : HeckeCharacter D) (hreg : Harris.IsRelativelyRegular F ξ) (hconj : Harris.IsConjugateInverse ξ)
    {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u))
    (heu : LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
      (towerPadicField v u).canonicalTopologicalData eu)
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    ∃ y ∈ weilImage.{0, uW, uP} F L c v,
      LocalWeil.realizeExact (padicField v) (LocalWeil.includeUnitary (padicField v) y) =
        continuousTwist (localUnramifiedCharacter (padicField v) z)
          (continuousInduceAlong (completionWeilMap v u)
            (extensionWeilMap_isOpenEmbedding _ _ _)
            (characterClass.{0, uW}
              (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
                (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))) := by
  obtain ⟨I, hI, hrest⟩ := hc
  let A := inducedReciprocityRepresentation.{0, uW} c F D L hrest.2.1 ξ
  have hAirr : A.IsIrreducible := inducedReciprocityRepresentation_isIrreducible c F D L hrest.2.1 ξ hreg
  have hAu : A.IsUnitary := inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse
    c F D L hrest.2.1 hconj
  have hassoc : IsWeaklyAssociatedClass.{0, uW, uP} A π :=
    weakInductionAssociation_of_local LocalClassField.geometricWeilReciprocityExistenceUniqueness
      localRelativeWeilMapExistence hlir c ⟨I, hI, hrest⟩ hrest.2.1 F D L π ξ hπ
  let t := placeAbove L v
  obtain ⟨rec, hrec, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField v t.1) (towerPadicField v t.1).canonicalTopologicalData
  obtain ⟨ι, hι⟩ := localRelativeWeilMapExistence I hI c hrest F L v t.1 rec hrec
  let := (padicField v).algebra
  obtain ⟨hA, d, -, -, -, -, hd, -⟩ := exists_witnessedGenerator_localSupportTC.{0, uW, uP, 0}
    hcalip hacc hasi ⟨I, hI, hrest⟩ v A hAirr hAu π hassoc t rec ι hι
    (padicField v) rfl (AlgEquiv.refl : (padicField v).Carrier ≃ₐ[Padic (residuePrime v)]
      (padicField v).Carrier)
  have hLocal := continuousRestrict_inducedReciprocityRepresentation_class hlir hrest.2.1 ξ
    t.1 rec ι hι u eu heu
  have hdLocal := hd.trans ((restrict_ofRepresentation _ _ _ _ _).symm.trans hLocal)
  obtain ⟨d', hd'⟩ :=
    exists_witnessedGenerator_unramifiedTwist localTransferReciprocity ⟨I, hI, hrest⟩ d z hz
  exact ⟨d'.weilElement, witnessed_weil_mem d', hd'.trans (congrArg _ hdLocal)⟩

end Langlands.Henniart.Numerical
