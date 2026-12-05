import Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC
import Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonUnitarySupportTC

/-! # The comparison submodule on a monomial generator, from unitary support comparison

The theorem `exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer_of_unitarySupport`
has the conclusion of `exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer`, with
`IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement` in place of
`Unramified.CyclicStrongBaseChangeSupportStatement`. The proof is that of the latter, with
the witnessed generators supplied by
`exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport`. -/

noncomputable section

set_option autoImplicit false

universe uK uW uP uV

namespace Langlands.Henniart.Numerical

open Global Global.CompletionPadic Global.AdelicFunctoriality Global.PoleComparison
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open VirtualRepresentation VirtualRepresentation.RelativeGlobal ExactGrothendieckGroup
open Weil.Local Automorphic Correspondence LocalFactor.CommonClosure

private theorem completionWeilTransport_unramifiedCharacter_unitarySupport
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

private theorem carrierPostcompose_henniartCompositeMap_witnessed_unitarySupport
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
/-- The corrected local class of a monomial induction is the exact realization of a
member of the comparison submodule of the two transported composites, given an
enumeration of the weak cyclic base change of its cuspidal induction by associated
relative Weil representations whose direct sum is the restriction, assuming the cyclic
base change comparison for unitary supports. -/
theorem exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer_of_unitarySupport
    (hlTower : LocalRelativeWeilMapTowerStatement.{0})
    (hlir : LocalInducedRestrictionStatement.{uW, 0})
    (hcalip : CuspidalAllLocalIrreduciblePresentationExistenceStatement.{0, uP})
    (hacc : AssociatedCentralCharacterStatement.{0, uW, uP})
    (hasi : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hunit : IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP})
    (hc : IsArithmeticClassFamily c) (hRestr : FundamentalClass.Restriction c)
    {p : ℕ} [Fact p.Prime] (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S)
    (hweak : IsWeakCyclicBaseChange S Ch)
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
    (htransfer : ∃ (k : ℕ) (πE : Fin k → PositiveRankCuspidalClass E)
          (A : Fin k → FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L)),
          (∀ i, (A i).IsIrreducible ∧ (A i).IsUnitary ∧
            RelativeWeilGroup.IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE i).2) ∧
          (letI := relativeGaloisTopology F L
           letI := relativeGaloisTopology E L
           Nonempty (FiniteRepresentation.Equiv
            (FiniteRepresentation.restrict
              (RelativeWeilGroup.restrictionInclusion c F L E hRestr).toMonoidHom
              (RelativeWeilGroup.inducedReciprocityRepresentation.{0, uW} c F D L hRestr ξ))
            (FiniteRepresentation.directSum A))) ∧
          IsobaricData.IsUnitary (Finset.univ.val.map πE : IsobaricData E) ∧
          IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP} (Finset.univ.val.map πE)
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)))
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
  obtain ⟨k, πE, B, hB, hSum, hDE, hBC⟩ := htransfer
  have hAirr : A.IsIrreducible :=
    inducedReciprocityRepresentation_isIrreducible c F D L hRestr ξ hreg
  have hAu : A.IsUnitary := inducedReciprocityRepresentation_isUnitary_of_isConjugateInverse
    c F D L hRestr hconj
  have hassoc : IsWeaklyAssociatedClass.{0, uW, uP} A π :=
    weakInductionAssociation_of_local LocalClassField.geometricWeilReciprocityExistenceUniqueness
      localRelativeWeilMapExistence hlir c hc hRestr F D L π ξ hπ
  obtain ⟨hA, dF, dE, hdF, hW, hAut⟩ :=
    exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport
    hlTower hcalip hacc hasi hunit hc hRestr S Ch hweak hCh hdegree v w hw t rec ι hι hpF hpE
    αF αE hα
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
      simp only [ΦF, ΦE, x, y,
        carrierPostcompose_henniartCompositeMap_witnessed_unitarySupport _ _ _ hTF,
        carrierPostcompose_henniartCompositeMap_witnessed_unitarySupport _ _ _ hTE]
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
    completionWeilTransport_unramifiedCharacter_unitarySupport]
  congr 1
  rw [← hExact]
  exact ((continuousRestrict_completionWeilTransport_eq_iff v hpF S.base αF dF.weilElement
    x.val).mpr rfl).symm

end Monomial

end Langlands.Henniart.Numerical
