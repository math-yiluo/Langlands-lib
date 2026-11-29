import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.BaseChange.CyclicGlobalizationWithSplitPlaces
import Langlands.BaseChange.DeterminantTwistFieldEquiv
import Langlands.BaseChange.DiscreteSeriesSigmaLiftSmallRank
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.BaseChange.EllipticNormCriterion
import Langlands.BaseChange.EllipticTransfer
import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.GenericSigmaEllipticDiscreteStatement
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.HarmonicAnalysis.CharacterTransport
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Induction.BinaryProduct
import Langlands.Representation.MatrixCoefficient.GroupTransport
import Langlands.Representation.RankinSelberg.FieldTransport.Factors
import Langlands.Representation.Whittaker.Transport
import Langlands.Representation.Whittaker.Twist
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationStatement
import Langlands.Weil.Representation.ContinuityProof

/-!
# Discrete-series σ-lifts from globalization and the elliptic criterion

`DiscreteSeriesSigmaLiftReductionStatement` derives `DiscreteSeriesSigmaLiftStatement`
(Henniart–Lemaire 2011, II.4.6, Théorème (1), and II.4.7; Arthur–Clozel 1989, Chapter 1,
Theorem 6.2 (a)) from discrete-series globalization, global cuspidal cyclic base change with
two split supercuspidal places, finite elliptic trace separation and the generic σ-elliptic
criterion; `discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion` proves it, by the
global method of Arthur–Clozel, Chapter 1, §6.3. This module does not prove the four
hypotheses. See `DiscreteSeriesSigmaLiftReduction.md`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.BaseChange

open Automorphic GeneralLinear Global Global.AdelicFunctoriality HarmonicAnalysis
open JacquetLanglands MeasureTheory QuotientIntegration TraceFormula Whittaker
open scoped NumberField FiniteExtension WithZero

universe u v uV uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section EllipticTest

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l r : ℕ}
  [T2Space (GeneralLinear (r + 1) F)] [LocallyCompactSpace (GeneralLinear (r + 1) F)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) F)]
  [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear (r + 1) F) V} {hπ : IsAdmissible π}
  {ρ : Representation ℂ (GeneralLinear (r + 1) E) W} {hρ : IsAdmissible ρ}

set_option maxHeartbeats 1200000 in
private theorem isSigmaDiscreteSeries_of_elliptic_trace_separation
    (hSep : EllipticDiscreteTraceSeparationStatement.{u, u, uV, uV})
    (hCrit : GenericSigmaEllipticDiscreteStatement.{u, v, uW}) (hE : IsCyclicAlgebra σ l)
    (hi : π.IsIrreducible) (hsq : IsEssentiallySquareIntegrable π)
    {A : SigmaIntertwiner σ (r + 1) ρ} {c : ℂ} (hLift : IsSigmaLift σ l π hπ ρ hρ A c)
    (ψ : UnitaryAdditiveCharacter E) (hgen : IsGeneric ψ r ρ)
    (ζ : Subgroup.center (GeneralLinear (r + 1) E) →* ℂˣ)
    (hζ : HasCentralCharacterRep ρ ζ) (hζu : ∀ z, ‖(ζ z : ℂ)‖ = 1) :
    IsSigmaDiscreteSeries σ (r + 1) ρ := by
  let : Module.Finite F E := hE.1
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  let : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  let μF : Measure (GeneralLinear (r + 1) F) := Measure.haar
  let μE : Measure (GeneralLinear (r + 1) E) := Measure.haar
  let H := (Units.map (Algebra.norm F : E →* F)).range
  have hH : IsOpen (H : Set Fˣ) := hE.normRange_isOpen_finiteIndex.1
  have : H.FiniteIndex := hE.normRange_isOpen_finiteIndex.2
  have htest : ∃ f : SchwartzBruhat (GeneralLinear (r + 1) F),
      IsEllipticSupported f ∧ (∀ g, f g ≠ 0 → determinant g ∈ H) ∧
        Character.distribution μF π hπ f ≠ 0 := by
    by_contra hnil
    have hz (f : SchwartzBruhat (GeneralLinear (r + 1) F)) (hf : IsEllipticSupported f)
        (hdet : ∀ g, f g ≠ 0 → determinant g ∈ H) :
        Character.distribution μF π hπ f = 0 * Character.distribution μF π hπ f := by
      rw [zero_mul]
      by_contra hne
      exact hnil ⟨f, hf, hdet, hne⟩
    exact (ellipticTwistRigidity_of_separation hSep F (r + 1) (Nat.succ_pos r) H hH
      μF π hπ π hπ hi hi hsq hsq 0 hz).1 rfl
  obtain ⟨f, hf, hdet, htr⟩ := htest
  have hnorm : VanishesOffNorms σ l μF f :=
    vanishesOffNorms_of_isNorm_support hE μF fun g hg =>
      (ellipticNormCriterion F E σ l (r + 1) hE g (hf g hg)).2 (hdet g hg)
  obtain ⟨φ, hφ, hmatch⟩ := (ellipticTransfer F E σ l (r + 1) hE μF μE
    inferInstance inferInstance).2 f hf hnorm
  have hvan : SigmaOrbitalIntegralsVanishOffElliptic σ l μE φ := by
    intro δ _ hδ μδ _ _ νδ _
    have hz : twistedOrbitFunction (entrywiseAut σ (r + 1)) δ (φ : _ → ℂ) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [twistedOrbitFunction_mk, Pi.zero_apply]
        by_contra hne
        exact hδ ((isSigmaElliptic_twistedConj_iff hE x δ).mp (hφ _ hne))
    simp only [sigmaOrbitalIntegral, twistedOrbitalIntegral, hz, Pi.zero_apply, integral_zero]
  have htr' : twistedDistribution μE ρ hρ A.toLinearMap φ ≠ 0 := by
    rw [hLift.2 μF μE φ f hmatch]
    exact mul_ne_zero hLift.1 htr
  exact hCrit F E σ l r hE ρ hρ ψ hgen ζ hζ hζu A μE φ hvan htr'

end EllipticTest

section Transport

variable {E : Type v} [Field E] [TopologicalSpace E]
  {E' : Type} [Field E'] [TopologicalSpace E']
  {W : Type uW} [AddCommGroup W] [Module ℂ W] {r : ℕ}

private theorem exists_generic_pullback (b : E ≃+* E') (hb : Continuous b)
    (hb' : Continuous b.symm) (B : Representation ℂ (GeneralLinear (r + 1) E') W)
    {ψ' : UnitaryAdditiveCharacter E'} (hB : IsGeneric ψ' r B) :
    ∃ ψ : UnitaryAdditiveCharacter E,
      IsGeneric ψ r (B.comp (fieldEquiv (r + 1) b hb hb').toMonoidHom) := by
  let ψ := ψ'.comapSurjective b.toAddMonoidHom hb b.surjective
  let e := fieldEquiv (r + 1) b hb hb'
  refine ⟨ψ, (isIrreducible_comp_continuousMulEquiv_iff B e).mpr hB.1,
    (isAdmissible_comp_continuousMulEquiv_iff B e).mpr hB.2.1, ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hB.2.2
  let f := RankinSelberg.FieldTransport.glFunctionalEquiv b hb hb'
    (ψ := ψ) (ψ' := ψ') (fun _ => rfl) r B
  exact ⟨f.symm ℓ, hℓ⟩

private theorem isGeneric_detTwist
    {B : Representation ℂ (GeneralLinear (r + 1) E) W} {ψ : UnitaryAdditiveCharacter E}
    (hB : IsGeneric ψ r B) (η : Eˣ →* ℂˣ) (hη : IsAdmissible (twist (η.comp determinant) B)) :
    IsGeneric ψ r (twist (η.comp determinant) B) := by
  obtain ⟨ℓ, hℓ⟩ := hB.2.2
  exact ⟨(isIrreducible_twist_iff _ B).mpr hB.1, hη,
    determinantTwistFunctionalEquiv ψ η B ℓ, hℓ⟩

private theorem exists_unitaryCentralCharacter_comp_detTwist
    (b : E ≃+* E') (hb : Continuous b) (hb' : Continuous b.symm)
    {B : Representation ℂ (GeneralLinear (r + 1) E') W}
    (χ : Subgroup.center (GeneralLinear (r + 1) E') →* ℂˣ)
    (hχ : HasCentralCharacterRep B χ) (hχu : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (η : Eˣ →* ℂˣ) (hη : ∀ t, ‖(η t : ℂ)‖ = 1) :
    ∃ ζ : Subgroup.center (GeneralLinear (r + 1) E) →* ℂˣ,
      HasCentralCharacterRep
        (twist (η.comp determinant) (B.comp (fieldEquiv (r + 1) b hb hb').toMonoidHom)) ζ ∧
        ∀ z, ‖(ζ z : ℂ)‖ = 1 := by
  let e := fieldEquiv (r + 1) b hb hb'
  let ec := Subgroup.centerCongr e.toMulEquiv
  let ζ := ((η.comp determinant).comp (Subgroup.center (GeneralLinear (r + 1) E)).subtype) *
    χ.comp ec.toMonoidHom
  refine ⟨ζ, ?_, fun z => ?_⟩
  · intro z x
    change (η (determinant z.val) : ℂ) • B (ec z).val x = _
    rw [hχ (ec z) x, smul_smul]
    rfl
  · change ‖(η (determinant z.val) : ℂ) * (χ (ec z) : ℂ)‖ = 1
    rw [norm_mul, hη, hχu, mul_one]

end Transport

local instance rationalGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance continuousGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance smoothGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance automorphicGroup (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance localGroup {K : Type} [Field K] [NumberField K]
    {n : ℕ} {p : FinitePlace K} (D : LocalRealization K n p) :
    AddCommGroup D.Space := Submodule.addCommGroup _

set_option maxHeartbeats 7500000 in
private theorem discreteSeriesSigmaLift_of_squareIntegrable
    (hDiscrete : GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uV, 0})
    (hLift : CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0})
    (hSep : EllipticDiscreteTraceSeparationStatement.{u, u, uV, uV})
    (hCrit : GenericSigmaEllipticDiscreteStatement.{u, v, uW})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l r : ℕ)
    (hσ : IsCyclicAlgebra σ l) (hr : 0 < r) :
    letI : Module.Finite F E := hσ.1
    haveI := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    haveI := generalLinear_t2Space_of_finite F E (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (r + 1) F) V) (hπ : IsAdmissible π),
      π.IsIrreducible → IsSquareIntegrable π →
      ∃ (W : Type uW) (_ : AddCommGroup W) (_ : Module ℂ W)
        (ρ : Representation ℂ (GeneralLinear (r + 1) E) W) (hρ : IsAdmissible ρ)
        (A : SigmaIntertwiner σ (r + 1) ρ) (c : ℂ),
        ρ.IsIrreducible ∧ IsSigmaLift σ l π hπ ρ hρ A c ∧ IsSigmaDiscreteSeries σ (r + 1) ρ := by
  let : Module.Finite F E := hσ.1
  let := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  let := generalLinear_t2Space_of_finite F E (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  intro V _ _ π hπ hiπ hπsq
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  obtain ⟨K, L, fK, nK, fL, nL, aKL, gKL, cKL, compactK, compactL,
    σ₀, hσ₀, hσinf, p, w, hw, a, b, ha, ha', hb, hb', hab, hσb, v₁, v₂,
    hv₁, hv₂, h₁₂, hσ₁, hσ₂⟩ := cyclicGlobalizationWithSplitPlaces F E σ l hσ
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
  let aG := fieldEquiv (r + 1) a ha ha'
  let bG := fieldEquiv (r + 1) b hb hb'
  let R : Representation ℂ (GeneralLinear (r + 1) F') V := π.comp aG.symm.toMonoidHom
  have hRsq : IsSquareIntegrable R := by
    let : MeasurableSpace (GeneralLinear (r + 1) F ⧸
        Subgroup.center (GeneralLinear (r + 1) F)) := centralQuotientMeasurableSpace F (r + 1)
    let := centralQuotientBorelSpace F (r + 1)
    let : MeasurableSpace (GeneralLinear (r + 1) F' ⧸
        Subgroup.center (GeneralLinear (r + 1) F')) := centralQuotientMeasurableSpace F' (r + 1)
    let := centralQuotientBorelSpace F' (r + 1)
    intro μ hμ
    let := (centralQuotientCongr aG.symm).isHaarMeasure_map μ
    exact isSquareIntegrableModCenter_comp_continuousMulEquiv π aG.symm μ (hπsq _)
  have hiR : R.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ aG.symm).2 hiπ
  obtain ⟨S, D, hS, hD, hD₁, hD₂, χ, hχ, hχu, ⟨eD⟩⟩ :=
    hDiscrete K p v₁ v₂ hv₁.symm hv₂.symm h₁₂ r hr V R hRsq.isAdmissible hiR hRsq
  obtain ⟨T, P, hT, _, _, _, hPσ, hPI⟩ :=
    hLift K L σ₀ l hσ₀ hσinf r S D hS hD v₁ v₂ h₁₂ hσ₁ hσ₂ hD₁ hD₂
  let B := P.localComponent w.1
  have hB := (hPI w.1).2
  have htP : IsLiftAtDistinguishedTensor w hw σ₀ l (D.localComponent p) B := by
    have h := hPσ p w hw
    dsimp only [IsLiftAtDistinguishedTensor, tensorUniqueCompletion_toRingHom_eq]
    dsimp only [tensorPlaceAboveRepresentation, tensorPlaceAboveHom] at h
    exact h
  obtain ⟨A₀, c, hA₀⟩ :=
    distinguishedTensorLiftTransport K L r p w hw σ₀ l _ B (hD p).2 hB htP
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
  let ω : Quasicharacter F := ⟨χ.comp aU.toMonoidHom, hχc.comp (ha.units_map a.toMonoidHom)⟩
  let πω := twist (ω.toMonoidHom.comp determinant) π
  have eR : π.Equiv (R.comp aG.toMonoidHom) :=
    equivOfRepresentationEq (MonoidHom.ext fun g => (congrArg π (aG.symm_apply_apply g)).symm)
  have eπω : πω.Equiv ((D.localComponent p).representation.comp aG.toMonoidHom) :=
    (pullbackDeterminantTwistEquiv a eR χ).trans (BinaryTensor.compEquiv eD aG.toMonoidHom)
  have hmap : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have hmap' : Continuous (algebraMap F' E') := FiniteExtension.continuous_completionMap p w.1
  let B' := B.representation.comp bG.toMonoidHom
  obtain ⟨hπω', hB', A₁, -, hA₁⟩ := sigmaLiftFieldEquivTransport F E F' E' (r + 1) l
    a b ha ha' hb hb' hmap hmap' hab σ (uniquePlaceCompletionAutEquiv w hw σ₀) hσb
    (D.localComponent p).representation B.representation (hD p).2 hB A₀ c hA₀
  have hπω : IsAdmissible πω := (isAdmissible_iff_of_equiv eπω).mpr hπω'
  have hA₁' := hA₁.transport hπω eπω.symm hB' (Representation.Equiv.refl B')
  let ωinv : Quasicharacter F := ⟨ω.toMonoidHom⁻¹, ω.continuous.inv⟩
  let N := Units.map (Algebra.norm F : E →* F)
  let η := ωinv.toMonoidHom.comp N
  let ρ₀ := twist (η.comp determinant) B'
  obtain ⟨hπ', hρ₀, A₂, -, hA₂⟩ := sigmaLiftFieldTwist F E σ l (r + 1) hσ
    V B.Space πω hπω B' hB' _ c hA₁' ωinv
  have eπ' : (twist (ωinv.toMonoidHom.comp determinant) πω).Equiv π :=
    equivOfRepresentationEq (by simp only [πω, ωinv, MonoidHom.inv_comp, twist_inv_twist])
  obtain ⟨ψ₀, hgen₀⟩ := P.exists_generic_at_completion hT w.1 (hPI w.1).1 hB
  obtain ⟨ψ, hgen'⟩ := exists_generic_pullback b hb hb' B.representation hgen₀
  have hgen : IsGeneric ψ r ρ₀ := isGeneric_detTwist hgen' η hρ₀
  obtain ⟨χT, hχTu, hχT⟩ := hT
  let χUpper : HeckeCharacter L := χT
  let eZ : E'ˣ ≃* Subgroup.center (GeneralLinear (r + 1) E') :=
    MulEquiv.ofBijective scalarToCenter ⟨fun _ _ h =>
      (scalarEmbedding (R := E') (Nat.succ_pos r)).injective (congrArg Subtype.val h),
      fun z => by
        obtain ⟨t, ht⟩ : ∃ t : E'ˣ, scalar t = z.val := by
          simpa only [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
            using z.property
        exact ⟨t, Subtype.ext ht⟩⟩
  let ζ₀ := (χUpper.finiteComponent w.1).toMonoidHom.comp eZ.symm.toMonoidHom
  have hζ₀ : HasCentralCharacterRep B.representation ζ₀ := by
    intro z x
    have hz : scalar (eZ.symm z) = z.val := congrArg Subtype.val (eZ.apply_symm_apply z)
    change B.representation z.val x = _
    rw [← hz]
    exact B.representation_scalar_of_hasCentralCharacter χT
      (P.localComponent_hasCentralCharacter w.1 χT hχT) (eZ.symm z) x
  have hζ₀u (z) : ‖(ζ₀ z : ℂ)‖ = 1 := hχTu (finiteClassInclusion L w.1 (eZ.symm z))
  have hηu (t : Eˣ) : ‖(η t : ℂ)‖ = 1 := by
    change ‖(((χ (aU (N t)))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχu, inv_one]
  obtain ⟨ζ, hζ, hζu⟩ := exists_unitaryCentralCharacter_comp_detTwist b hb hb' ζ₀ hζ₀ hζ₀u η hηu
  let ρ := universeLiftRepresentation.{uW} ρ₀
  let eρ := universeLiftEquiv.{uW} ρ₀
  have hρ : IsAdmissible ρ := (isAdmissible_iff_of_equiv eρ).mp hρ₀
  have hA : IsSigmaLift σ l π hπ ρ hρ (A₂.transport eρ) c := hA₂.transport hπ eπ' hρ eρ
  have hgenρ := (isGeneric_iff_of_equiv ψ r eρ).mp hgen
  exact ⟨ULift.{uW} B.Space, inferInstance, inferInstance, ρ, hρ, A₂.transport eρ, c, hgenρ.1, hA,
    isSigmaDiscreteSeries_of_elliptic_trace_separation hSep hCrit hσ hiπ
      hπsq.isEssentiallySquareIntegrable hA ψ hgenρ ζ (HasCentralCharacterRep.of_equiv eρ hζ) hζu⟩

/-- The discrete-series lifting statement follows from discrete-series globalization,
cuspidal cyclic lifting, finite elliptic trace separation, and the generic σ-elliptic
criterion. -/
def DiscreteSeriesSigmaLiftReductionStatement.{uF, uE, uLower, uUpper} : Prop :=
  GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uLower, 0} →
  CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0} →
  EllipticDiscreteTraceSeparationStatement.{uF, uF, uLower, uLower} →
  GenericSigmaEllipticDiscreteStatement.{uF, uE, uUpper} →
  DiscreteSeriesSigmaLiftStatement.{uF, uE, uLower, uUpper}

set_option maxHeartbeats 2500000 in
/-- Construct the σ-lift through a cuspidal presentation in higher rank and by
norm characters in ranks zero and one. -/
theorem discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion :
    DiscreteSeriesSigmaLiftReductionStatement.{u, v, uV, uW} := by
  intro hDiscrete hLift hSep hCrit F _ _ _ _ _ E _ _ _ _ _ σ l n hσ
  let : Module.Finite F E := hσ.1
  let (m : ℕ) := LocalFieldTopology.generalLinear_t2Space F m
  let (m : ℕ) := LocalFieldTopology.generalLinear_locallyCompactSpace F m
  let (m : ℕ) := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F m
  let (m : ℕ) := generalLinear_t2Space_of_finite F E m
  let (m : ℕ) := generalLinear_locallyCompactSpace_of_finite F E m
  let (m : ℕ) := generalLinear_totallyDisconnectedSpace_of_finite F E m
  rcases n with _ | _ | k
  · intro V _ _ π hπ hiπ _
    obtain ⟨W, hW, mW, ρ, hρ, A, hI, hA, hdisc⟩ :=
      discreteSeriesSigmaLift_of_rank_le_one F E σ l 0 hσ (by decide) π hπ hiπ
    exact ⟨W, hW, mW, ρ, hρ, A, 1, hI, hA, hdisc⟩
  · intro V _ _ π hπ hiπ _
    obtain ⟨W, hW, mW, ρ, hρ, A, hI, hA, hdisc⟩ :=
      discreteSeriesSigmaLift_of_rank_le_one F E σ l 1 hσ (by decide) π hπ hiπ
    exact ⟨W, hW, mW, ρ, hρ, A, 1, hI, hA, hdisc⟩
  · intro V _ _ π hπ hiπ hsq
    by_cases hπsq : IsSquareIntegrable π
    · obtain ⟨W, hW, mW, ρ, hρ, A, c, hI, hA, hdisc⟩ :=
        discreteSeriesSigmaLift_of_squareIntegrable hDiscrete hLift hSep hCrit
          F E σ l (k + 1) hσ (Nat.succ_pos k) π hπ hiπ hπsq
      exact ⟨W, hW, mW, ρ, hρ, A, c, hI, hA, fun _ => hdisc⟩
    · obtain ⟨s, hs⟩ := hsq
      let ω : Quasicharacter F := ⟨realPowerCharacter (Plancherel.fieldNormUnits F) (-s),
        ((Plancherel.fieldNormUnits_isLocallyConstant F).comp
          (positiveUnitsToComplex.comp (Units.map (NNReal.rpowMonoidHom (-s))))).continuous⟩
      let π₀ := twist (ω.toMonoidHom.comp determinant) π
      have hπ₀sq : IsSquareIntegrable π₀ := hs
      have hiπ₀ : π₀.IsIrreducible := (isIrreducible_twist_iff _ π).mpr hiπ
      obtain ⟨W, hW, mW, ρ₀, hρ₀, A₀, c, hI, hA₀, _⟩ :=
        discreteSeriesSigmaLift_of_squareIntegrable hDiscrete hLift hSep hCrit
          F E σ l (k + 1) hσ (Nat.succ_pos k) π₀ hπ₀sq.isAdmissible hiπ₀ hπ₀sq
      let ωinv : Quasicharacter F := ⟨ω.toMonoidHom⁻¹, ω.continuous.inv⟩
      obtain ⟨hπ', hρ, A, -, hA⟩ := sigmaLiftFieldTwist F E σ l (k + 2) hσ
        V W π₀ hπ₀sq.isAdmissible ρ₀ hρ₀ A₀ c hA₀ ωinv
      have eπ : (twist (ωinv.toMonoidHom.comp determinant) π₀).Equiv π :=
        equivOfRepresentationEq (by simp only [π₀, ωinv, MonoidHom.inv_comp, twist_inv_twist])
      exact ⟨W, hW, mW, _, hρ, A, c, (isIrreducible_twist_iff _ ρ₀).mpr hI,
        hA.transport hπ eπ hρ (Representation.Equiv.refl _), fun h => (hπsq h).elim⟩

end Langlands.BaseChange
