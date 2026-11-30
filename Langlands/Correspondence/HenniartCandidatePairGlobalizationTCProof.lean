import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTower
import Langlands.ClassFieldTheory.Global.TowerFamilyGaloisOverfield
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Correspondence.HenniartCandidatePairGlobalizationTCStatement
import Langlands.Correspondence.HenniartCertifiedCyclicBaseChangeTwistEquivarianceProof
import Langlands.Correspondence.HenniartCyclicComparisonAssemblyTC
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationProof
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerProof
import Langlands.Global.Arithmetic.HenniartPrescribedBrauerSpan
import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionExact
import Langlands.Global.Factors.RelativePolePairingProof
import Langlands.LocalFactor.CommonClosurePairedFactoring
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof

/-!
# Compatible candidates from simultaneous CM globalization

`certifiedCandidatePairGlobalizationTC` proves
`CertifiedCandidatePairGlobalizationTCStatement` at independent universes
`uK`, `uW`, `uV`, and `uP`. The proof uses one Galois overfield for the two
families of CM globalizations. Relative pole pairing and the composite-map
hypothesis give the candidate maps. Their compatibility follows by checking the
comparison submodule on the prescribed Brauer generators, including the
unramified correction of Henniart (2000), §3.7.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.AdelicFunctoriality Global.CompletionPadic Global.PoleComparison
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open LocalFactor.CommonClosure Weil.Local VirtualRepresentation ExactGrothendieckGroup
open VirtualRepresentation.RelativeGlobal Automorphic Correspondence Numerical

private theorem exists_upperBound
    {p : ℕ} [Fact p.Prime] (S : CyclicPrimeStep.{uK} p)
    (B : Extension S.base) [IsGalois S.base.Carrier B.field] :
    ∃ T : Extension S.top, IsGalois S.top.Carrier T.field ∧
      weilSubgroup S.top T = (weilSubgroup S.base B).comap
        (extensionWeilMap S.base S.top S.embedding).toMonoidHom := by
  have : CharZero S.base.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) S.base.Carrier).injective
  have : IsGalois S.base.Carrier (AlgebraicClosure S.base.Carrier) := ⟨⟩
  have : CharZero S.top.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) S.top.Carrier).injective
  have : IsGalois S.top.Carrier (AlgebraicClosure S.top.Carrier) := ⟨⟩
  let f := extensionGaloisMap S.base S.top S.embedding
  let U := B.field.fixingSubgroup.comap f.toMonoidHom
  have hNormal : U.Normal :=
    (IsGalois.fixingSubgroup_normal_of_isGalois B.field).comap f.toMonoidHom
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup S.top.Carrier)) :=
    ((InfiniteGalois.isOpen_iff_finite B.field).mpr
      (inferInstance : FiniteDimensional S.base.Carrier B.field)).preimage f.continuous
  let Uc : ClosedSubgroup (Field.absoluteGaloisGroup S.top.Carrier) :=
    ⟨U, U.isClosed_of_isOpen hU⟩
  let E := IntermediateField.fixedField U
  have hE : E.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField Uc
  have : FiniteDimensional S.top.Carrier E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hE]; exact hU)
  refine ⟨⟨E, inferInstance⟩, IsGalois.of_fixedField_normal_subgroup U (hn := hNormal), ?_⟩
  ext g
  change localProjection S.top g ∈ E.fixingSubgroup ↔
    localProjection S.base (extensionWeilMap S.base S.top S.embedding g) ∈ B.field.fixingSubgroup
  rw [hE, localProjection_extensionWeilMap]
  rfl

set_option maxHeartbeats 4000000 in
/-- Compatible candidate pairs from the common finite Galois bound, the simultaneous CM
realization and the tower comparison of local-to-relative Weil maps, together with the
seven global inputs of `CertifiedCandidatePairGlobalizationTCStatement`. The CM bases
give candidates over a single global Galois overfield. The lower comparison submodule
contains the full finite-factoring span, and the upper composite contains its prescribed
finite-factoring span. -/
theorem certifiedCandidatePairCompatibility_of_globalInputs
    (hBound : PairedFactoringGaloisBoundStatement.{uK, uK, uK, uK})
    (hCM : HenniartCyclicCommonBaseRealizationStatement.{uK})
    (hTower : LocalRelativeWeilMapTowerStatement.{0})
    (hHarris : Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP})
    (hInduction : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hPole : RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP})
    (hComposite : HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW})
    (hUnique : BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV})
    (hStrong :
      Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP})
    (hTransfer : HenniartMonomialCyclicTransferStatement.{uW, uP}) :
    CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV} := by
  intro p _ S Ch _ hCh QF _ _ qF QE _ _ qE
  obtain ⟨B, hBG, -, hBF, hBE⟩ := hBound S.base S.top S.embedding qF qE
  obtain ⟨C, hCG, hC⟩ := exists_upperBound S B
  have hCE : weilSubgroup S.top C ≤ factoringKernelClosure S.top qE := by
    rw [hC]
    exact hBE
  obtain ⟨F, E, _, _, _, _, _, _, _, _, v, w, ιF, ιE, hDegree, hw, hpF, hpE,
    hιF, hιFs, hιE, hιEs, hSquare, hFamilyF, hFamilyE⟩ := hCM p S B C
  have hGal : Nat.card (E ≃ₐ[F] E) = Nat.card S.Gal := by
    let := S.algebra
    have := S.isGalois
    have : FiniteDimensional S.base.Carrier S.top.Carrier :=
      extensionAlgebra_finiteDimensional S.base S.top S.embedding
    rw [IsGalois.card_aut_eq_finrank, hDegree]
    exact (IsGalois.card_aut_eq_finrank S.base.Carrier S.top.Carrier).symm
  have : Fact (Nat.card S.Gal).Prime := ⟨S.card_prime⟩
  have : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card hGal
  have : Finite S.Gal := Nat.finite_of_card_ne_zero S.card_prime.ne_zero
  have : Nontrivial S.Gal := Finite.one_lt_card_iff_nontrivial.mp S.card_prime.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : S.Gal)
  have hTw := certifiedCyclicBaseChangeTwistEquivariance hUnique p S Ch σ hσ (hCh σ hσ)
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  have : CompactSpace (AdeleQuotient E) := compactSpace_adeleQuotient E
  let := (padicFieldAt v hpF).algebra
  let := (padicFieldAt w.1 hpE).algebra
  let αF := completionAlgEquivOfContinuous v S.base hpF ιF hιFs
  let αE := completionAlgEquivOfContinuous w.1 S.top hpE ιE hιEs
  have hα (x : S.base.Carrier) :
      αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x) := by
    apply ιE.injective
    rw [hSquare]
    change αE.symm (αE (S.embedding x)) = S.embedding (αF.symm (αF x))
    rw [αE.symm_apply_apply, αF.symm_apply_apply]
  unfold Harris.HasCommonBaseConfigurations at hFamilyF hFamilyE
  choose DF LF iDF iLF nDF nLF cDF cLF aDF aLF aDLF K₀F PF PsF φF φsF θF hConfF hPlaceF hIsoF
    using hFamilyF
  choose DE LE iDE iLE nDE nLE cDE cLE aDE aLE aDLE K₀E PE PsE φE φsE θE hConfE hPlaceE hIsoE
    using hFamilyE
  have : Finite {D : Extension S.base // D.field ≤ B.field} := finite_extension_le S.base B
  have : Finite {D : Extension S.top // D.field ≤ C.field} := finite_extension_le S.top C
  let L := towerFamilyGaloisOverfield F E
    (fun i : {D : Extension S.base // D.field ≤ B.field} => DF i.1 i.2)
    (fun i : {D : Extension S.top // D.field ≤ C.field} => DE i.1 i.2)
  choose I hI using ClassFieldTheory.Local.localRelativeClassFormation.{0}
  have hI' : ∀ (s : ℕ) [Fact s.Prime], (I s).RelativeClassFormation ∧ (I s).ArithmeticNormalization :=
    fun s _ => ⟨(hI s).2.1, (hI s).1⟩
  obtain ⟨c, hc, -⟩ := globalFundamentalClassStatement.{0}.2 I hI'
  have hcar : IsArithmeticClassFamily c := ⟨I, hI', hc⟩
  let ψF := HeckeFunctionalEquation.standardFiniteAdditiveComponent F v
  let ψE := HeckeFunctionalEquation.standardFiniteAdditiveComponent E w.1
  have hpcF := hPole F L.carrier c hcar v ψF
  have hpcE := hPole E L.carrier c hcar w.1 ψE
  obtain ⟨-, -, TF, hTF, -⟩ := relativePolePairing.{0, uW, uP} F L.carrier c hcar v ψF hpcF
  obtain ⟨-, -, TE, hTE, -⟩ := relativePolePairing.{0, uW, uP} E L.carrier c hcar w.1 ψE hpcE
  let ΦF := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.base
    (henniartCompositeMap F L.carrier c v hpF S.base αF TF)
  let ΦE := LatticeMap.carrierPostcompose.{uK, uW, 0, uV} S.top
    (henniartCompositeMap E L.carrier c w.1 hpE S.top αE TE)
  have hΦF : LatticeMap.HenniartProperties.{uK, uW, uV, uW} S.base ΦF :=
    LatticeMap.henniartProperties_carrierPostcompose S.base _
      (hComposite F L.carrier c hcar v ψF hpcF TF hTF p hpF S.base αF)
  have hΦE : LatticeMap.HenniartProperties.{uK, uW, uV, uW} S.top ΦE :=
    LatticeMap.henniartProperties_carrierPostcompose S.top _
      (hComposite E L.carrier c hcar w.1 ψE hpcE TE hTE p hpE S.top αE)
  let tE := placeAbove L.carrier w.1
  have : tE.1.asIdeal.LiesOver w.1.asIdeal := tE.2
  let t : FinitePlacesAbove L.carrier v :=
    ⟨tE.1, Ideal.LiesOver.trans tE.1.asIdeal w.1.asIdeal v.asIdeal⟩
  have : t.1.asIdeal.LiesOver w.1.asIdeal := tE.2
  obtain ⟨rec, hrec, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField v t.1) (towerPadicField v t.1).canonicalTopologicalData
  obtain ⟨loc, hloc⟩ := localRelativeWeilMapExistence I hI' c hc F L.carrier v t.1 rec hrec
  let XF := (LocalWeil.realizeExact S.base).comp (LocalWeil.includeUnitary S.base)
  let XE := (LocalWeil.realizeExact S.top).comp (LocalWeil.includeUnitary S.top)
  let VF := (candidatePairCompatibleSubmodule S Ch ΦF ΦE).map (XF.comp (Submodule.subtype _))
  let WE := (weilImage.{0, uW, uP} E L.carrier c w.1).map
    (completionWeilLatticeEquiv w.1 hpE S.top αE).toLinearMap
  let VE := LinearMap.range (XE.comp WE.subtype)
  have hCoverF (x : LocalWeil.UnitaryLattice.{uK, uW} S.base)
      (hx : x ∈ LocalWeil.unitaryFiniteFactoringSupported S.base qF) : XF x ∈ VF := by
    refine realizeExact_includeUnitary_mem_of_induced.{uK, 0, uW, uK} S.base qF B hBF hpF
      (padicField v) (completionWeilTransportEquiv v hpF S.base αF) VF ?_ x hx
    intro D hD A hA η hη
    let := L.algebraLowerMember ⟨D, hD⟩
    have := L.lowerTower ⟨D, hD⟩
    obtain ⟨u, _, _, ξ, r, π, eu, z, hreg, hconj, hπ, heu, hz, heq⟩ :=
      exists_regularHeckeInduction_realizeExactTC_at.{uK, uW, uP} hHarris
        harrisDatumCharacterRealizationExactStabilizer LocalClassField.commonClosureReciprocityExistence
        S.base v ιF hιF hιFs hpF D (K₀F D hD) (PF D hD) (PsF D hD)
        (φF D hD) (φsF D hD) (θF D hD) (hConfF D hD) (hPlaceF D hD) (hIsoF D hD) A hA η hη
    obtain ⟨y, hy, hExact⟩ := exists_candidatePairCompatibleSubmodule_inducedTC
      hTower localInducedRestriction cuspidalAllLocalIrreduciblePresentationExistence
      associatedCentralCharacter hInduction hStrong hTransfer hcar hc.2.1 S Ch hCh hTw hDegree
      hw t rec loc hloc hpF hpE αF αE hα TF TE hTF hTE u ξ hreg hconj π hπ eu heu z hz hΦF.1 hΦE.1
    exact ⟨y, hy, hExact.trans (congrArg (continuousRestrict (completionWeilTransport v hpF S.base αF)) heq)⟩
  have hCoverE (x : LocalWeil.UnitaryLattice.{uK, uW} S.top)
      (hx : x ∈ LocalWeil.unitaryFiniteFactoringSupported S.top qE) : XE x ∈ VE := by
    refine realizeExact_includeUnitary_mem_of_induced.{uK, 0, uW, uK} S.top qE C hCE hpE
      (padicField w.1) (completionWeilTransportEquiv w.1 hpE S.top αE) VE ?_ x hx
    intro D hD A hA η hη
    let := L.algebraUpperMember ⟨D, hD⟩
    have := L.upperTower ⟨D, hD⟩
    obtain ⟨u, _, _, ξ, r, π, eu, z, hreg, hconj, hπ, heu, hz, heq⟩ :=
      exists_regularHeckeInduction_realizeExactTC_at.{uK, uW, uP} hHarris
        harrisDatumCharacterRealizationExactStabilizer LocalClassField.commonClosureReciprocityExistence
        S.top w.1 ιE hιE hιEs hpE D (K₀E D hD) (PE D hD) (PsE D hD)
        (φE D hD) (φsE D hD) (θE D hD) (hConfE D hD) (hPlaceE D hD) (hIsoE D hD) A hA η hη
    obtain ⟨y, hy, hExact⟩ :=
      exists_weilImage_realizeExact_monomialTC (L := L.carrier)
        localInducedRestriction cuspidalAllLocalIrreduciblePresentationExistence
        associatedCentralCharacter hInduction hcar w.1 u ξ hreg hconj π hπ eu heu z hz
    let y' := (completionWeilLatticeEquiv w.1 hpE S.top αE).submoduleMap _ ⟨y, hy⟩
    refine ⟨y', ?_⟩
    have hTransport :=
      (continuousRestrict_completionWeilTransport_eq_iff w.1 hpE S.top αE y y'.val).mpr rfl
    exact hTransport.symm.trans
      (congrArg (continuousRestrict (completionWeilTransport w.1 hpE S.top αE))
        (hExact.trans heq))
  refine ⟨_, _, ΦF, _, _, ΦE, ⟨?_, hΦF⟩, ⟨?_, hΦE⟩, ?_⟩
  · intro x hx
    obtain ⟨y, _, heq⟩ := hCoverF x hx
    have hxy := Weil.realizeExact_includeUnitary_injective (localWeilGroup S.base) heq
    exact hxy ▸ y.property
  · intro x hx
    obtain ⟨y, heq⟩ := hCoverE x hx
    have hxy := Weil.realizeExact_includeUnitary_injective (localWeilGroup S.top) heq
    exact hxy ▸ y.property
  · exact isCandidatePairBaseChangeCompatible_of_exact_cover S Ch ΦF ΦE qF
      (fun x hx => hCoverF x.val hx)

/-- The seven named global inputs give compatible candidate pairs: the common finite
Galois bound, the simultaneous CM realization and the tower comparison are the theorems
`exists_finiteGalois_pairedFactoring`, `henniartCyclicCommonBaseRealization` and
`localRelativeWeilMapTower`. -/
theorem certifiedCandidatePairGlobalizationTC :
    CertifiedCandidatePairGlobalizationTCStatement.{uK, uW, uV, uP} :=
  certifiedCandidatePairCompatibility_of_globalInputs.{uK, uW, uV, uP}
    exists_finiteGalois_pairedFactoring henniartCyclicCommonBaseRealization
    localRelativeWeilMapTower

end Langlands.Henniart
