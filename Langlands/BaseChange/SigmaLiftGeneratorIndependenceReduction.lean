import Langlands.Automorphic.Unramified.ContragredientWeakInduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityTCStatement
import Langlands.Automorphic.Unramified.CyclicRegularInductionExistenceReductionProof
import Langlands.BaseChange.CyclicGlobalizationGeneratorChange
import Langlands.BaseChange.CyclicGlobalizationWithSplitPlacesTCStatement
import Langlands.BaseChange.DeterminantTwistFieldEquiv
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.BaseChange.RankOneSigmaLiftGeneratorChange
import Langlands.BaseChange.SigmaLiftGeneratorIndependenceStatement
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.BaseChange.SigmaLiftUniquenessStatement
import Langlands.Global.CompletionPadic
import Langlands.Global.Factors.CuspidalPairFactorData
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Induction.BinaryProduct
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationStatement
import Langlands.Weil.Representation.ContinuityProof

/-! # Comparing generators using a common cuspidal presentation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.BaseChange

open Automorphic Automorphic.Unramified GeneralLinear Global Global.AdelicFunctoriality
open HarmonicAnalysis JacquetLanglands MeasureTheory TraceFormula
open Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open scoped NumberField FiniteExtension WithZero

universe u v uV uW

private local instance rationalGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance continuousGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance smoothGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance automorphicGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance localGroup {K : Type} [Field K] [NumberField K]
    {n : ℕ} {p : FinitePlace K} (D : LocalRealization K n p) :
    AddCommGroup D.Space := Submodule.addCommGroup _

set_option maxHeartbeats 6000000 in
private theorem exists_common_upper_component
    (hLift : CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0})
    (hRec : CuspidalEulerConstituentRecoveryTCStatement.{0, 0})
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [NumberField.IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ τ : L ≃ₐ[K] L) (l : ℕ) (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l)
    (hσinf : ∀ z : NumberField.InfinitePlace K, IsCyclicShiftSplit K L z.Completion σ l)
    (hτinf : ∀ z : NumberField.InfinitePlace K, IsCyclicShiftSplit K L z.Completion τ l)
    {r : ℕ} {T : CuspidalOperatorRealization K r}
    (D : CuspidalSpectralPresentation.{0, 0} T)
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T)
    (hD : HasIrreducibleAdmissibleComponents D)
    (v₁ v₂ : FinitePlace K) (h₁₂ : v₁ ≠ v₂)
    (hσ₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l)
    (hσ₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l)
    (hτ₁ : IsCyclicShiftSplit K L (v₁.adicCompletion K) τ l)
    (hτ₂ : IsCyclicShiftSplit K L (v₂.adicCompletion K) τ l)
    (hD₁ : (D.localComponent v₁).IsSupercuspidal)
    (hD₂ : (D.localComponent v₂).IsSupercuspidal)
    {p : FinitePlace K} (w : FinitePlacesAbove L p)
    (hw : ∀ z : FinitePlacesAbove L p, z = w) :
    ∃ (B : LocalRealization L (r + 1) w.1) (hB : B.IsAdmissible),
      B.IsIrreducible ∧
      IsLiftAtDistinguishedCompletion w (uniquePlaceCompletionAutEquiv w hw σ) l
        (D.localComponent p) B (hD p).2 hB ∧
      IsLiftAtDistinguishedCompletion w (uniquePlaceCompletionAutEquiv w hw τ) l
        (D.localComponent p) B (hD p).2 hB := by
  obtain ⟨S, P, -, hP, -, -, hPσ, hPI⟩ :=
    hLift K L σ l hσ hσinf r T D hT hD v₁ v₂ h₁₂ hσ₁ hσ₂ hD₁ hD₂
  obtain ⟨U, Q, -, hQ, -, -, hQτ, hQI⟩ :=
    hLift K L τ l hτ hτinf r T D hT hD v₁ v₂ h₁₂ hτ₁ hτ₂ hD₁ hD₂
  let : NumberField.IsTotallyComplex L := NumberField.isTotallyComplex_of_algebra K L
  have hc : S.isoClass = U.isoClass :=
    CuspidalOperatorRealization.IsoClass.eq_of_sameEulerPolynomials (hRec L)
      ⟨S, P, rfl, rfl⟩ ⟨U, Q, rfl, rfl⟩
      (CyclicRegularInductionExistence.arithmeticWeakBaseChange_sameEulerPolynomials hP hQ)
  obtain ⟨eSU⟩ := (S.isoClass_eq_iff U).mp hc
  obtain ⟨eP⟩ := ((P.localComponent w.1).isoClass_eq_iff _).mp
    (P.transport_localComponent_isoClass eSU w.1).symm
  obtain ⟨eQ⟩ := (P.transport eSU).nonempty_localComponent_equiv Q w.1
    ((isIrreducible_iff_of_equiv eP).mp (hPI w.1).1) (hQI w.1).1
  have htP : IsLiftAtDistinguishedTensor w hw σ l (D.localComponent p) (P.localComponent w.1) := by
    have h := hPσ p w hw
    dsimp only [IsLiftAtDistinguishedTensor, tensorUniqueCompletion_toRingHom_eq]
    dsimp only [tensorPlaceAboveRepresentation, tensorPlaceAboveHom] at h
    exact h
  have htQ : IsLiftAtDistinguishedTensor w hw τ l (D.localComponent p) (Q.localComponent w.1) := by
    have h := hQτ p w hw
    dsimp only [IsLiftAtDistinguishedTensor, tensorUniqueCompletion_toRingHom_eq]
    dsimp only [tensorPlaceAboveRepresentation, tensorPlaceAboveHom] at h
    exact h
  refine ⟨P.localComponent w.1, (hPI w.1).2, (hPI w.1).1,
    distinguishedTensorLiftTransport K L r p w hw σ l _ _ (hD p).2 (hPI w.1).2 htP, ?_⟩
  obtain ⟨J, c, hJ⟩ :=
    distinguishedTensorLiftTransport K L r p w hw τ l _ _ (hD p).2 (hQI w.1).2 htQ
  let F := p.adicCompletion K
  let E := w.1.adicCompletion L
  let : ValuativeRel F := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData p).localField
  let : ValuativeRel E := (CompletionPadic.topologicalData w.1).valuativeRel
  let : IsNonarchimedeanLocalField E := (CompletionPadic.topologicalData w.1).localField
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : TotallyDisconnectedSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  let : T2Space (GeneralLinear (r + 1) E) := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) E) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  let : TotallyDisconnectedSpace (GeneralLinear (r + 1) E) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let e := (eP.trans eQ).symm
  exact ⟨J.transport e, c, hJ.transport (hD p).2 (Representation.Equiv.refl _)
    (hPI w.1).2 e⟩

set_option maxHeartbeats 7500000 in
private theorem generatorIndependence_positiveRank
    (hGlobalize : CyclicGlobalizationWithSplitPlacesTCStatement.{u, v})
    (hDiscrete : GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uV, 0})
    (hLift : CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0})
    (hRec : CuspidalEulerConstituentRecoveryTCStatement.{0, 0})
    (hUnique : SigmaLiftUniquenessStatement.{u, v, uV, uW, 0})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ τ : E ≃ₐ[F] E) (l r : ℕ)
    (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l) (hr : 0 < r) :
    haveI : Module.Finite F E := hσ.1
    haveI := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    haveI := generalLinear_t2Space_of_finite F E (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (r + 1) F) V) (hπ : IsAdmissible π),
      π.IsIrreducible → IsEssentiallySquareIntegrable π →
    ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (r + 1) E) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible →
    ∀ (A : SigmaIntertwiner σ (r + 1) ρ) (c : ℂ), IsSigmaLift σ l π hπ ρ hρ A c →
      ∃ (A' : SigmaIntertwiner τ (r + 1) ρ) (c' : ℂ), IsSigmaLift τ l π hπ ρ hρ A' c' := by
  let : Module.Finite F E := hσ.1
  let := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  let := generalLinear_t2Space_of_finite F E (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  intro V _ _ π hπ hiπ hsq W _ _ ρ hρ hiρ A c hσLift
  obtain ⟨K, L, fK, nK, fL, nL, aKL, gKL, cKL, compactK, compactL, complexK,
    σ₀, hσ₀, hσinf, p, w, hw, a, b, ha, ha', hb, hb', hab, hσb, v₁, v₂,
    hv₁, hv₂, h₁₂, hσ₁, hσ₂⟩ := hGlobalize F E σ l hσ
  obtain ⟨k, hk, hτ₀, hτb⟩ := exists_generatorChange_at_uniquePlace w hw b hσ hτ hσ₀ hσb
  let F' := p.adicCompletion K
  let E' := w.1.adicCompletion L
  let : ValuativeRel F' := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField F' := (CompletionPadic.topologicalData p).localField
  let : ValuativeRel E' := (CompletionPadic.topologicalData w.1).valuativeRel
  let : IsNonarchimedeanLocalField E' := (CompletionPadic.topologicalData w.1).localField
  let : T2Space (GeneralLinear (r + 1) F') := LocalFieldTopology.generalLinear_t2Space F' (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F') :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F' (r + 1)
  let : TotallyDisconnectedSpace (GeneralLinear (r + 1) F') :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F' (r + 1)
  let : T2Space (GeneralLinear (r + 1) E') := LocalFieldTopology.generalLinear_t2Space E' (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) E') :=
    LocalFieldTopology.generalLinear_locallyCompactSpace E' (r + 1)
  let : TotallyDisconnectedSpace (GeneralLinear (r + 1) E') :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E' (r + 1)
  obtain ⟨s, hs⟩ := hsq
  let α := realPowerCharacter (Plancherel.fieldNormUnits F) (-s)
  let π₀ := twist (α.comp determinant) π
  have hπ₀sq : IsSquareIntegrable π₀ := hs
  have hα : Continuous α :=
    ((Plancherel.fieldNormUnits_isLocallyConstant F).comp
      (positiveUnitsToComplex.comp (Units.map (NNReal.rpowMonoidHom (-s))))).continuous
  let aG := fieldEquiv (r + 1) a ha ha'
  let bG := fieldEquiv (r + 1) b hb hb'
  let R : Representation ℂ (GeneralLinear (r + 1) F') V := π₀.comp aG.symm.toMonoidHom
  have hRsq : IsSquareIntegrable R := by
    let : MeasurableSpace (GeneralLinear (r + 1) F ⧸
        Subgroup.center (GeneralLinear (r + 1) F)) := centralQuotientMeasurableSpace F (r + 1)
    let := centralQuotientBorelSpace F (r + 1)
    let : MeasurableSpace (GeneralLinear (r + 1) F' ⧸
        Subgroup.center (GeneralLinear (r + 1) F')) := centralQuotientMeasurableSpace F' (r + 1)
    let := centralQuotientBorelSpace F' (r + 1)
    intro μ hμ
    let := (centralQuotientCongr aG.symm).isHaarMeasure_map μ
    exact isSquareIntegrableModCenter_comp_continuousMulEquiv π₀ aG.symm μ (hπ₀sq _)
  have hiR : R.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ aG.symm).2
    ((isIrreducible_twist_iff _ π).2 hiπ)
  obtain ⟨S, D, hS, hD, hD₁, hD₂, χ, hχ, -, ⟨eD⟩⟩ :=
    hDiscrete K p v₁ v₂ hv₁.symm hv₂.symm h₁₂ r hr V R hRsq.isAdmissible hiR hRsq
  have hl : 0 < l := hσ₀.pos
  obtain ⟨B, hB, hiB, ⟨Aσ, cσ, hLiftσ⟩, ⟨Aτ, cτ, hLiftτ⟩⟩ :=
    exists_common_upper_component hLift hRec σ₀ (σ₀ ^ k) l hσ₀ hτ₀
      hσinf (fun z => (hσinf z).of_coprime_pow hl hk) D hS hD v₁ v₂ h₁₂
      hσ₁ hσ₂ (hσ₁.of_coprime_pow hl hk) (hσ₂.of_coprime_pow hl hk) hD₁ hD₂ w hw
  have hχc : Continuous χ := by
    have hU : IsOpen {x : F'ˣ | Valued.v (x : F') = (1 : ℤᵐ⁰)} := by
      have hopen := (Valued.isOpen_sphere F' (r := 1) one_ne_zero).preimage Units.continuous_val
      convert hopen using 1
      ext x
      exact (Valued.v.restrict_eq_one_iff (x := (x : F'))).symm
    let vUnits := Units.map (Valued.v : Valuation F' ℤᵐ⁰).toMonoidHom
    have hker (x : F'ˣ) : x ∈ vUnits.ker ↔ Valued.v (x : F') = 1 :=
      MonoidHom.mem_ker.trans Units.ext_iff
    have hv : IsOpen (vUnits.ker : Set F'ˣ) := by
      convert hU using 1
      exact Set.ext hker
    exact Weil.continuous_of_open_kernel χ
      (Subgroup.isOpen_mono (fun x hx => hχ x ((hker x).mp hx)) hv)
  let aU := Units.mapEquiv a.toMulEquiv
  let ω : Quasicharacter F := ⟨(χ.comp aU.toMonoidHom) * α,
    (hχc.comp (ha.units_map a.toMonoidHom)).mul hα⟩
  have eR : π₀.Equiv (R.comp aG.toMonoidHom) :=
    equivOfRepresentationEq (MonoidHom.ext fun g => (congrArg π₀ (aG.symm_apply_apply g)).symm)
  let πω := twist (ω.toMonoidHom.comp determinant) π
  let N := Units.map (Algebra.norm F : E →* F)
  let ρω := twist ((ω.toMonoidHom.comp N).comp determinant) ρ
  have eπω : πω.Equiv ((D.localComponent p).representation.comp aG.toMonoidHom) := by
    change (twist (((χ.comp aU.toMonoidHom) * α).comp determinant) π).Equiv _
    rw [MonoidHom.mul_comp, ← twist_twist]
    exact (pullbackDeterminantTwistEquiv a eR χ).trans (BinaryTensor.compEquiv eD aG.toMonoidHom)
  have hmap : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have hmap' : Continuous (algebraMap F' E') := FiniteExtension.continuous_completionMap p w.1
  obtain ⟨_, hBσ, Iσ, -, hBσLift⟩ := sigmaLiftFieldEquivTransport F E F' E' (r + 1) l
    a b ha ha' hb hb' hmap hmap' hab σ (uniquePlaceCompletionAutEquiv w hw σ₀) hσb
    (D.localComponent p).representation B.representation (hD p).2 hB Aσ cσ hLiftσ
  obtain ⟨_, hBτ, Iτ, -, hBτLift⟩ := sigmaLiftFieldEquivTransport F E F' E' (r + 1) l
    a b ha ha' hb hb' hmap hmap' hab τ (uniquePlaceCompletionAutEquiv w hw (σ₀ ^ k)) hτb
    (D.localComponent p).representation B.representation (hD p).2 hB Aτ cτ hLiftτ
  obtain ⟨hπω, hρω, Aω, -, hωLift⟩ := sigmaLiftFieldTwist F E σ l (r + 1) hσ
    V W π hπ ρ hρ A c hσLift ω
  have hBσLift' := hBσLift.transport hπω eπω.symm hBσ (Representation.Equiv.refl _)
  have hBτLift' := hBτLift.transport hπω eπω.symm hBτ (Representation.Equiv.refl _)
  have hiB' := (isIrreducible_comp_continuousMulEquiv_iff B.representation bG).2 hiB
  obtain ⟨eρ⟩ := hUnique F E σ l (r + 1) hσ πω hπω
    ((isIrreducible_twist_iff _ π).2 hiπ) ρω hρω ((isIrreducible_twist_iff _ ρ).2 hiρ)
    _ hBσ hiB' Aω (Iσ.transport (Representation.Equiv.refl _)) c cσ hωLift hBσLift'
  have hτω := hBτLift'.transport hπω (Representation.Equiv.refl _) hρω eρ.symm
  let ωinv : Quasicharacter F := ⟨ω.toMonoidHom⁻¹, ω.continuous.inv⟩
  obtain ⟨hπ', hρ', A', -, hτLift⟩ := sigmaLiftFieldTwist F E τ l (r + 1) hτ
    V W πω hπω ρω hρω _ cτ hτω ωinv
  have eπ' : (twist (ωinv.toMonoidHom.comp determinant) πω).Equiv π :=
    equivOfRepresentationEq (by simp only [πω, ωinv, MonoidHom.inv_comp, twist_inv_twist])
  have eρ' : (twist ((ωinv.toMonoidHom.comp N).comp determinant) ρω).Equiv ρ :=
    equivOfRepresentationEq (by simp only [ρω, ωinv, MonoidHom.inv_comp, twist_inv_twist])
  exact ⟨A'.transport eρ', cτ, hτLift.transport hπ eπ' hρ eρ'⟩

private theorem rankZeroSigmaLift_changeGenerator
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [T2Space (GeneralLinear 0 F)] [LocallyCompactSpace (GeneralLinear 0 F)]
    [TotallyDisconnectedSpace (GeneralLinear 0 F)]
    [T2Space (GeneralLinear 0 E)] [LocallyCompactSpace (GeneralLinear 0 E)]
    [TotallyDisconnectedSpace (GeneralLinear 0 E)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {σ τ : E ≃ₐ[F] E} {l : ℕ}
    {π : Representation ℂ (GeneralLinear 0 F) V} {hπ : IsAdmissible π}
    {ρ : Representation ℂ (GeneralLinear 0 E) W} {hρ : IsAdmissible ρ}
    {A : SigmaIntertwiner σ 0 ρ} {c : ℂ} (hA : IsSigmaLift σ l π hπ ρ hρ A c) :
    ∃ A' : SigmaIntertwiner τ 0 ρ, IsSigmaLift τ l π hπ ρ hρ A' c := by
  let : Subsingleton (GeneralLinear 0 E) := subsingleton_of_rank_eq_zero rfl
  have hAut : entrywiseAut σ 0 = entrywiseAut τ 0 :=
    MulEquiv.ext fun _ => Subsingleton.elim _ _
  have hN (δ : GeneralLinear 0 E) : cyclicNorm σ l δ = cyclicNorm τ l δ :=
    Subsingleton.elim _ _
  let A' : SigmaIntertwiner τ 0 ρ := Representation.Equiv.mk A.toLinearEquiv (fun g => by
    change A.toLinearMap ∘ₗ ρ g = ρ (entrywiseAut τ 0 g) ∘ₗ A.toLinearMap
    rw [← hAut]
    exact A.comp_apply_eq g)
  refine ⟨A', hA.1, ?_⟩
  intro μF _ μE _ φ f h
  apply hA.2 μF μE φ f
  unfold AreConcordant VanishesOffNorms IsNorm IsNormAssociated ConcordAt IsAssociatedMeasure at h ⊢
  dsimp only [sigmaCentralizer, sigmaOrbitalIntegral] at h ⊢
  rw [hAut]
  simpa only [hN] using h

/-- The two-generator reduction via totally complex cyclic field globalization,
discrete-series globalization, arbitrary-degree cuspidal lifting, recovery
from upper Euler polynomials, and fixed-generator local uniqueness. -/
def SigmaLiftGeneratorIndependenceReductionStatement : Prop :=
  CyclicGlobalizationWithSplitPlacesTCStatement.{u, v} →
  GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uV, 0} →
  CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0} →
  CuspidalEulerConstituentRecoveryTCStatement.{0, 0} →
  SigmaLiftUniquenessStatement.{u, v, uV, uW, 0} →
  SigmaLiftGeneratorIndependenceStatement.{u, v, uV, uW}

/-- For rank at least two, compare the cuspidal lifts of a common global
presentation and apply local uniqueness. Ranks zero and one compare the
local lift identities directly. -/
theorem sigmaLiftGeneratorIndependence_of_globalization_and_uniqueness :
    SigmaLiftGeneratorIndependenceReductionStatement.{u, v, uV, uW} := by
  intro hGlobalize hDiscrete hLift hRec hUnique F _ _ _ _ _ E _ _ _ _ _ σ τ l n hσ hτ
  let : Module.Finite F E := hσ.1
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := generalLinear_t2Space_of_finite F E n
  let := generalLinear_locallyCompactSpace_of_finite F E n
  let := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro V _ _ π hπ hiπ hsq W _ _ ρ hρ hiρ A c hA
  cases n with
  | zero =>
    obtain ⟨A', hA'⟩ := rankZeroSigmaLift_changeGenerator (τ := τ) hA
    exact ⟨A', c, hA'⟩
  | succ r =>
    let := LocalField.FiniteExtension.valuativeRel F E
    let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    cases r with
    | zero =>
      let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
      obtain ⟨A', -, hA'⟩ := rankOneSigmaLift_changeGenerator hσ hτ hiρ hA
      exact ⟨A', c, hA'⟩
    | succ r =>
      exact generatorIndependence_positiveRank hGlobalize hDiscrete hLift hRec hUnique F E
        σ τ l (r + 1) hσ hτ (Nat.succ_pos r) π hπ hiπ hsq ρ hρ hiρ A c hA

end Langlands.BaseChange
