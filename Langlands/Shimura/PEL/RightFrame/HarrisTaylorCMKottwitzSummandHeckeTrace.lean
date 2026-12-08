import Langlands.Shimura.PEL.HarrisAutomorphicHeckeCohomologyCount
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicSpectralHecke
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTensorTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelMultiplicityTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothSummandHilbert
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandCohomologyComparison

/-! # The finite Hecke trace on the cohomology of one spectral summand -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzGlobal KottwitzReal LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  {R : Type*} [CommRing R] (emb : R →+* ℂ) (w : LevelHeckeAlgebra R (inverseOpposite U.obj).subgroup)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "J" => (inverseOpposite U.obj).openSubgroup
local notation "hJ" => (inverseOpposite U.obj).isCompact
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Pair" => D.archimedeanPair C
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "πa" => D.automorphicCharacterFiniteAction C z χ₊
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) («V» := Auto) πa (J).toSubgroup
local notation "Form" => D.rationalCharacterFunctions C z χ₊
local notation "Level" => CMHarrisSmoothLevel D C χ₊ (J).toSubgroup
local notation "Ffin" => (cmHarrisSmoothLevelFinite D C χ J).toSubmodule

private local instance : AddCommGroup AutoLevel := @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)
private local instance : Module ℂ AutoLevel := @Submodule.module ℂ Auto _ _ _ (AutoLevel)
private local instance : AddCommGroup Level := @Submodule.addCommGroup ℂ Form _ _ _ (Level)
private local instance : Module ℂ Level := @Submodule.module ℂ Form _ _ _ (Level)
private local instance : AddCommGroup Ffin := @Submodule.addCommGroup ℂ Level _ _ _ Ffin
private local instance : Module ℂ Ffin := @Submodule.module ℂ Level _ _ _ Ffin

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)] [μH.IsHaarMeasure]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands) (hχ : Continuous χ)
  (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P (inverseOpposite U.obj).openSubgroup)))
  (μ₁ : Measure (normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
  (μf : Measure (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) [μf.IsHaarMeasure]
  (hvol : μf ((inverseOpposite U.obj).openSubgroup : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) = 1)
  (hμ : Measure.map (orbitProductCoordinates D.rationalInvolution) (μ₁.prod μf) = μH)

local notation "V" => Lp ℂ 2 ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "α" => quotientRealAction σ μH ν hν
local notation "hα" => inner_quotientRealAction σ μH ν hν
local notation "Jfix" => quotientLevelFixed σ μH ν hν (J).toSubgroup
local notation "Pj" => (P.val ⊓ Jfix : Submodule ℂ V)
local notation "Yfin" => finiteScaleTwistedHeckeSum σ ((π).comp (MonoidHom.inr G₁ Gf)) χ emb w.val

variable (W : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace W] (hWP : W ≤ P.val)
  (hWJ : W ≤ quotientLevelFixed D.rationalInvolution μH ν hν (inverseOpposite U.obj).subgroup)
  (hW₀ : W ≠ ⊥)
  (hW : ∀ (a : normOne D.rationalInvolution), ∀ x ∈ W,
    quotientRealAction D.rationalInvolution μH ν hν a x ∈ W)
  (hWirr : ∀ B : Submodule ℂ (Lp ℂ 2 ν), B ≤ W → IsClosed (B : Set (Lp ℂ 2 ν)) →
    (∀ (a : normOne D.rationalInvolution), ∀ x ∈ B,
      quotientRealAction D.rationalInvolution μH ν hν a x ∈ B) → B = ⊥ ∨ B = W)
  (w₀ : W) (hw₀ : ‖w₀‖ = 1) (s : ℂ)
  (hχi : Continuous (χ⁻¹ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ))
  (hs : HasDerivAt (fun t => (χ⁻¹
    (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ)) s 0)

local notation "M" => multiplicitySpace α Pj W hW hα hWirr w₀ hw₀
local notation "Mfix" => levelFixedMultiplicitySpace σ μH ν hν (J).toSubgroup P.val W hW hWirr w₀ hw₀
local notation "QW" => fullRealRepresentationAtLevel D C χ⁻¹ s μH ν hν J hJ W
  hWJ hW₀ hW hWirr hχi hs
local notation "Wfin" => (QW).finitePart.toSubmodule
local notation "jA" => D.kottwitzAutomorphicL2 C χ ν
local notation "jfin" => cmHarrisSmoothLevelFiniteL2 D C χ J hJ ν
local notation "NA" => cmHarrisAutomorphicSpectralSummand D C U χ μH ν hν S hχ hsm P
local notation "NF" => cmHarrisSmoothLevelSpectralSummand D C χ J hJ μH ν hν S P hχ (hsm P)
local notation "TA" => cmHarrisAutomorphicSpectralSummandHecke D C U χ emb w μH ν hν S P hχ hsm
local notation "fS" => cmHarrisAutomorphicToSmoothSpectralSummand D C U χ μH ν hν S P hχ hsm
local notation "e" => quotientLevelSummandTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ W
  hWP hW hWirr w₀ hw₀
local notation "eS" => cmHarrisSmoothLevelSpectralTensorEquiv D C χ J μH ν hν S P hJ hχ (hsm P)
  μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs

private local instance : CompleteSpace Pj :=
  ((S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν (J).toSubgroup)).completeSpace_coe
private local instance : AddCommGroup NA := @Submodule.addCommGroup ℂ AutoLevel _ _ _ NA
private local instance : Module ℂ NA := @Submodule.module ℂ AutoLevel _ _ _ NA
private local instance : AddCommGroup NF := @Submodule.addCommGroup ℂ Ffin _ _ _ NF
private local instance : Module ℂ NF := @Submodule.module ℂ Ffin _ _ _ NF

include hvol hμ in
omit [IsCMField F] [IsScalarTower E F A] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
private theorem exists_multiplicity_hecke_operator (Y : V →L[ℂ] V)
    (hY : ∀ x, Y x = ∫ g : Gf, compactFiniteTest σ χ (J).toSubgroup emb (J).isOpen hJ w.val g •
      π ((1, g) : H) x ∂μf) :
    ∃ B : M →ₗ[ℂ] M, (∀ m : M, (B m : V) = Yfin m) ∧
      LinearMap.trace ℂ M B = multiplicityTrace S P W hW hWirr w₀ hw₀ Y := by
  let eM : M ≃ₗ[ℂ] Mfix := LinearEquiv.ofEq _ _
    (multiplicitySpace_inf_levelFixed σ μH ν hν (J).toSubgroup P.val W (S.closed P) hW hWirr w₀ hw₀)
  let T := levelFixedMultiplicityCompression σ μH ν hν (J).toSubgroup P.val W (S.closed P) hW hWirr w₀ hw₀ Y
  let B := eM.symm.conj T.toLinearMap
  have htrace := multiplicityTrace_eq_trace_levelFixed σ μH ν hν (χ := χ) J hJ emb w
    μ₁ μf hvol hμ P.val W (S.closed P) (fun k => S.invariant P ((1, k) : H)) hW hWirr w₀ hw₀ Y hY
  have hcoe (m : M) : (eM m : V) = m := LinearEquiv.coe_ofEq_apply _ m
  refine ⟨B, ?_, ?_⟩
  · intro m
    have hm : (m : V) ∈ Pj := multiplicitySpace_le α Pj W hW hα hWirr w₀ hw₀ m.prop
    calc
      (B m : V) = (eM (B m) : V) := (hcoe (B m)).symm
      _ = (T (eM m) : V) := congrArg Subtype.val (eM.apply_symm_apply _)
      _ = Y (eM m) := htrace.1 (eM m)
      _ = Y m := congrArg Y (hcoe m)
      _ = Yfin m := (hY m).trans
        (integral_finiteHecke_eq_finiteScaleTwistedHeckeSum D U χ emb w μH ν hν μf hvol m hm.2)
  · change LinearMap.trace ℂ M (eM.symm.conj T.toLinearMap) = _
    rw [LinearMap.trace_conj']
    exact htrace.2.symm

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {B : Type} [AddCommGroup B] [Module K B] [Module.Finite K B]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation B)

local notation "κχ" => D.coefficientCharacterKAction C z χ₊⁻¹ (D.positiveRealScalarStabilizer_commute C) ρ
local notation "δχ" => D.coefficientCharacterLieAction C z χ₊⁻¹ (D.positiveRealScalarStabilizer_ad C) ρ

include hWP hvol hμ in
/-- On an automorphic spectral summand, the finite Hecke trace in relative cohomology
is the cohomology dimension of its real factor times the finite multiplicity trace. -/
theorem cmHarrisAutomorphicSpectralSummand_heckeTrace_eq_mul
    (hD : D.IsDivision) (hCoeff : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (Y : V →L[ℂ] V)
    (hY : ∀ x, Y x = ∫ g : Gf, compactFiniteTest σ χ (J).toSubgroup emb (J).isOpen hJ w.val g •
      π ((1, g) : H) x ∂μf) (i : ℕ) :
    LinearMap.trace ℂ _ ((Pair).cohomologyMap (tensorRightCoefficientIntertwiners κχ δχ TA) i) =
      (Module.finrank ℂ (relativeCohomology D C ρ QW i) : ℂ) *
        multiplicityTrace S P W hW hWirr w₀ hw₀ Y := by
  have hoperator : ∃ T : M →ₗ[ℂ] M, (∀ m : M, (T m : V) = Yfin m) ∧
      LinearMap.trace ℂ M T = multiplicityTrace S P W hW hWirr w₀ hw₀ Y :=
    exists_multiplicity_hecke_operator D U χ emb w μH ν hν S P μ₁ μf hvol hμ W hW hWirr w₀ hw₀ Y hY
  obtain ⟨T, hT, htr⟩ := hoperator
  let hPc := (S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν (J).toSubgroup)
  let : Module.Finite ℂ M := finiteDimensional_levelFixedMultiplicitySpace σ μH ν hν J hJ
    μ₁ μf hvol hμ Pj W hPc inf_le_right hW hWirr w₀ hw₀
  have hchar : χ₊⁻¹ = scalarCharacter D χ := by
    apply MonoidHom.ext
    intro a
    rw [MonoidHom.inv_apply, D.kottwitzPositiveScalarCharacter_apply, inv_inv, scalarCharacter_apply]
  let : Module.Finite ℂ ((Pair).tensorCohomology (QW).compactAction (QW).lie κχ δχ i) :=
    finiteDimensional_coefficientCharacterCohomology D C ρ hCoeff χ₊⁻¹ hchar QW i
  have hdim := finrank_coefficientCharacterCohomology D C ρ hCoeff χ₊⁻¹ hchar QW i
  have hF := cmHarrisAutomorphicToSmoothLevelFiniteCohomology_bijective D C U χ μH ν hν ρ hD i
  have hN := cmHarrisAutomorphicToSmoothSpectralSummandCohomology_bijective D C U χ μH ν hν S P hχ hsm
    κχ δχ i hD hF
  have hL2 (v : Wfin ⊗[ℂ] M) : jfin (eS v).val = (e ((Wfin).subtype.rTensor M v) : V) :=
    cmHarrisSmoothLevelSpectralTensorEquiv_L2 D C χ J μH ν hν S P hJ hχ (hsm P)
      μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs v
  have hj (a : NA) : jfin ((fS).val a).val = jA a.val.val :=
    cmHarrisAutomorphicToSmoothLevelFinite_L2 D C U χ μH ν hν a.val
  have hmap (a : NA) : (fS).val ((TA).val a) = eS (T.lTensor Wfin ((eS).symm ((fS).val a))) := by
    let b := (eS).symm ((fS).val a)
    have hb : jfin (eS b).val = jA a.val.val :=
      (congrArg (fun x : NF => jfin x.val) ((eS).apply_symm_apply ((fS).val a))).trans (hj a)
    let jW : Wfin →ₗ[ℂ] W := (Wfin).subtype
    have hcomp (v : Wfin ⊗[ℂ] M) :
        jW.rTensor M (T.lTensor Wfin v) = T.lTensor W (jW.rTensor M v) :=
      LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ jW T).trans
        (LinearMap.lTensor_comp_rTensor _ jW T).symm) v
    have hcomm := quotientLevelSummandTensorEquiv_commutant σ μH ν hν S P J hJ μ₁ μf hvol hμ
      W hWP hW hWirr w₀ hw₀ Yfin T
      (finiteScaleTwistedHeckeSum_commute_real D U χ emb w μH ν hν)
      (fun _ hv => finiteScaleTwistedHeckeSum_mem_levelSummand D U χ emb w μH ν hν S P hv) hT
      ((Wfin).subtype.rTensor M b)
    apply Subtype.ext
    apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
    calc
      jfin ((fS).val ((TA).val a)).val = jA ((TA).val a).val.val := hj _
      _ = Yfin (jA a.val.val) :=
        cmHarrisAutomorphicSpectralSummandHecke_L2 D C U χ emb w μH ν hν S P hχ hsm a
      _ = Yfin (e ((Wfin).subtype.rTensor M b)) :=
        congrArg (fun v : V => Yfin v) (hb.symm.trans (hL2 b))
      _ = (e (T.lTensor W ((Wfin).subtype.rTensor M b)) : V) := hcomm.symm
      _ = (e ((Wfin).subtype.rTensor M (T.lTensor Wfin b)) : V) :=
        congrArg (fun v => (e v : V)) (hcomp b).symm
      _ = jfin (eS (T.lTensor Wfin b)).val := (hL2 _).symm
  have htrace := trace_tensorCohomology_of_multiplicity_comparison (Pair) (QW).compactAction (QW).lie
    κχ δχ T i fS TA eS
    (cmHarrisSmoothLevelSpectralTensorEquiv_compact D C χ J μH ν hν S P hJ hχ (hsm P)
      μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs)
    (cmHarrisSmoothLevelSpectralTensorEquiv_lie D C χ J μH ν hν S P hJ hχ (hsm P)
      μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs)
    hN hmap
  exact htrace.trans (congrArg₂ (· * ·) (congrArg (fun m : ℕ => (m : ℂ)) hdim) htr)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
