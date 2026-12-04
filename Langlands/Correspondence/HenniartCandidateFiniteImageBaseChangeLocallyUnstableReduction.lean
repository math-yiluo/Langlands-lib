import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement
import Langlands.Correspondence.HenniartCandidatePairFiniteImageReductionProof
import Langlands.Correspondence.HenniartCandidatePairGlobalizationTCProof
import Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC
import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatumJointClosure
import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationAuxiliaryProof
import Langlands.Global.Arithmetic.HenniartHarrisDatumJointClosureSpacedProof
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement
import Langlands.Global.Arithmetic.HenniartAuxiliaryLocalNonstability
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof

/-! # Finite-image compatibility from the locally unstable monomial cyclic transfer -/

noncomputable section

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.AdelicFunctoriality Global.CompletionPadic Global.PoleComparison
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open LocalFactor.CommonClosure Weil.Local VirtualRepresentation ExactGrothendieckGroup
open VirtualRepresentation.RelativeGlobal Automorphic Correspondence Numerical

/-- The seven global inputs for finite-image compatibility, with the cyclic transfer
receiving the local alternative at the auxiliary place. The other six hypotheses
and the conclusion are those of `CandidateFiniteImageBaseChangeSpacedReductionStatement`. -/
def CandidateFiniteImageBaseChangeLocallyUnstableReductionStatement : Prop :=
  Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW} →
  BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV} →
  Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}

/-- A normal extension has the same image under its inclusion and an embedding
through the intermediate inducing field. -/
private theorem inclusion_in_tower_of_embedding {F E D L : Type}
    [Field F] [Field E] [Field D] [Field L] [Algebra F E] [Algebra F D]
    [Algebra F L] [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
    [Normal F E] (j : E →ₐ[F] D) (x : E) :
    ∃ d : D, algebraMap D L d = algebraMap E L x := by
  let ι := IsScalarTower.toAlgHom F E L
  let ρ : E ≃ₐ[F] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let := Normal.of_algEquiv ρ
  let g := ((IsScalarTower.toAlgHom F D L).comp j).comp ρ.symm.toAlgHom
  have hx : ι x ∈ g.fieldRange := by
    rw [AlgHom.fieldRange_of_normal g]
    exact (AlgHom.mem_fieldRange (f := ι)).mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange (f := g)).mp hx
  exact ⟨j (ρ.symm y), hy⟩

private theorem exists_upperBound_comap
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
/-- The simultaneous globalization with auxiliary completions supplies the local
alternative for the lower transfer and completes the compatible candidate pairs. -/
private theorem certifiedCandidatePairCompatibility_of_locallyUnstableInputs
    (hBound : PairedFactoringGaloisBoundStatement.{uK, uK, uK, uK})
    (hCM : HenniartCyclicCommonBaseRealizationAuxiliaryStatement.{uK})
    (hTower : LocalRelativeWeilMapTowerStatement.{0})
    (hRealize : HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uK, 0, 0, 0})
    (hRealizeJoint : HarrisDatumCharacterRealizationJointClosureSpacedStatement.{uK, 0, 0, 0})
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hInduction : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP})
    (hPole : RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP})
    (hComposite : HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW})
    (hUnique : BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV})
    (hStrong :
      Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP})
    (hTransfer : HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}) :
    CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV} := by
  intro p _ S Ch _ hCh QF _ _ qF QE _ _ qE
  obtain ⟨B, hBG, -, hBF, hBE⟩ := hBound S.base S.top S.embedding qF qE
  obtain ⟨C, hCG, hC⟩ := exists_upperBound_comap S B
  have hCE : weilSubgroup S.top C ≤ factoringKernelClosure S.top qE := by
    rw [hC]
    exact hBE
  obtain ⟨F, E, _, _, _, _, _, _, _, _, v, w, ιF, ιE, Taux, hDegree, hw, hpF, hpE,
    hιF, hιFs, hιE, hιEs, hSquare, hFamilyF, hFamilyE, hEvenF, _, _, -, -⟩ := hCM p S B C
  have hEvenE : Harris.HasEvenRealDegree E := hEvenF.of_algebra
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
  have hprime : (Module.finrank F E).Prime := by
    rw [hDegree]
    let := S.algebra
    let := S.isGalois
    have := extensionAlgebra_finiteDimensional S.base S.top S.embedding
    change (Module.finrank S.base.Carrier S.top.Carrier).Prime
    rw [← IsGalois.card_aut_eq_finrank]
    exact S.card_prime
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
  unfold Harris.HasCommonBaseConfigurationsWithAuxiliaryCompletion at hFamilyF
  unfold Harris.HasCommonBaseConfigurations at hFamilyE
  choose DF LF iDF iLF nDF nLF cDF cLF aDF aLF aDLF K₀F PF PsF φF φsF θF hConfF hPlaceF hIsoF
    hAuxF hAltF using hFamilyF
  choose DE LE iDE iLE nDE nLE cDE cLE aDE aLE aDLE K₀E PE PsE φE φsE θE hConfE hPlaceE hIsoE
    using hFamilyE
  have : Finite {D : Extension S.base // D.field ≤ B.field} := finite_extension_le S.base B
  have : Finite {D : Extension S.top // D.field ≤ C.field} := finite_extension_le S.top C
  -- The lower family is that of the normal closures, so that each lower Harris datum
  -- lies in the overfield.
  let L := towerFamilyGaloisOverfield F E
    (fun i : {D : Extension S.base // D.field ≤ B.field} => LF i.1 i.2)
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
    have : IsScalarTower F (DF D hD) (LF D hD) := (hConfF D hD).1
    let : Algebra (DF D hD) L.carrier :=
      ((algebraMap (LF D hD) L.carrier).comp (algebraMap (DF D hD) (LF D hD))).toAlgebra
    have : IsScalarTower (DF D hD) (LF D hD) L.carrier :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower F (DF D hD) L.carrier := IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply F (LF D hD) L.carrier,
        IsScalarTower.algebraMap_apply F (DF D hD) (LF D hD)]
      rfl
    obtain ⟨e, χ, χs, u, _, _, ξ, r, π, eu, z, he, hdatum, hstab, hreg, hconj, hπ, heu, hz, heq⟩ :=
      exists_regularHeckeInduction_datum_at_with_jointClosure.{uK, uW, uP} hHarris hRealizeJoint
        LocalClassField.commonClosureReciprocityExistence
        S.base v ιF hιF hιFs hpF D Taux (K₀F D hD) (PF D hD) (PsF D hD)
        (φF D hD) (φsF D hD) (θF D hD) (hConfF D hD) hEvenF (hPlaceF D hD) (hIsoF D hD)
        A hA η hη
    have hlocal (η : HeckeCharacter F) (hη : η.HasNormKernel E) :
        (∀ x : E, ∃ d : DF D hD, algebraMap (DF D hD) L.carrier d = algebraMap E L.carrier x) ∨
        ∀ S' : CuspidalOperatorRealization F r, S'.isoClass = π →
          ¬ S'.HasTwistStableSupercuspidalComponent.{0, uP} η (PsF D hD).v := by
      rcases hAltF D hD with hj | hnot
      · obtain ⟨j⟩ := hj
        exact Or.inl (inclusion_in_tower_of_embedding j)
      · obtain ⟨ws, κs, -, -, -, hsq⟩ := hAuxF D hD
        exact Or.inr (henniartAuxiliaryLocalNonstability.{uK, uW, uP} hInduction S.base D Taux
          (L := L.carrier) c hcar (K₀F D hD) (PF D hD) (PsF D hD) (φF D hD) (φsF D hD)
          (θF D hD) (hConfF D hD) ws κs hsq hnot e χ χs he hstab ξ hdatum π hπ η hη)
    have htr := hTransfer c hcar hc.2.1 F E (DF D hD) L.carrier (LF D hD) hprime ξ r π
      hreg hconj hπ S.base D e χ χs (K₀F D hD) (PF D hD) (PsF D hD) he hdatum hlocal
    obtain ⟨y, hy, hExact⟩ := exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer
      hTower localInducedRestriction cuspidalAllLocalIrreduciblePresentationExistence
      associatedCentralCharacter hInduction hStrong hcar hc.2.1 S Ch hCh hTw hDegree
      hw t rec loc hloc hpF hpE αF αE hα TF TE hTF hTE u ξ hreg hconj π hπ htr eu heu z hz
      hΦF.1 hΦE.1
    exact ⟨y, hy, hExact.trans (congrArg (continuousRestrict (completionWeilTransport v hpF S.base αF)) heq)⟩
  have hCoverE (x : LocalWeil.UnitaryLattice.{uK, uW} S.top)
      (hx : x ∈ LocalWeil.unitaryFiniteFactoringSupported S.top qE) : XE x ∈ VE := by
    refine realizeExact_includeUnitary_mem_of_induced.{uK, 0, uW, uK} S.top qE C hCE hpE
      (padicField w.1) (completionWeilTransportEquiv w.1 hpE S.top αE) VE ?_ x hx
    intro D hD A hA η hη
    let := L.algebraUpperMember ⟨D, hD⟩
    have := L.upperTower ⟨D, hD⟩
    obtain ⟨-, -, -, u, _, _, ξ, r, π, eu, z, -, -, hreg, hconj, hπ, heu, hz, heq⟩ :=
      exists_regularHeckeInduction_datum_at.{uK, uW, uP} hHarris hRealize
        LocalClassField.commonClosureReciprocityExistence
        S.top w.1 ιE hιE hιEs hpE D (K₀E D hD) (PE D hD) (PsE D hD)
        (φE D hD) (φsE D hD) (θE D hD) (hConfE D hD) hEvenE (hPlaceE D hD) (hIsoE D hD)
        A hA η hη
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

/-- The strengthened realization and the local norm-kernel twist obstruction
supply the auxiliary-place hypothesis of the cyclic transfer in the seven-input reduction. -/
theorem candidateFiniteImageBaseChangeLocallyUnstableReduction :
    CandidateFiniteImageBaseChangeLocallyUnstableReductionStatement.{uK, uW, uV, uP} := by
  intro hHarris hInduction hPole hComposite hUnique hStrong hTransfer
  exact candidatePairFiniteImageReduction.{uK, uW, uV}
    (certifiedCandidatePairCompatibility_of_locallyUnstableInputs.{uK, uW, uV, uP}
      exists_finiteGalois_pairedFactoring henniartCyclicCommonBaseRealizationAuxiliary
      localRelativeWeilMapTower harrisDatumCharacterRealizationExactStabilizerSpaced
      harrisDatumCharacterRealizationJointClosureSpaced
      hHarris hInduction hPole hComposite hUnique hStrong hTransfer)

end Langlands.Henniart
