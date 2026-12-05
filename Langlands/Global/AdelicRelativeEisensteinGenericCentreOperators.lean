import Langlands.Global.AdelicRelativeEisensteinReferenceSlices
import Langlands.Global.AdelicProperNestedParabolicMatrixRank
import Langlands.Global.AdelicRelativeEisensteinModulusCentralRestriction
import Langlands.Global.AdelicFiniteContinuedEisensteinCenterEquation
import Langlands.Global.AdelicFiniteEisensteinCenterQuotients
import Langlands.Global.AdelicRelativeLeviSliceCenterAction
import Langlands.Global.AdelicEqualAmbientParameterProjections
import Langlands.Global.AdelicMovingCenterShiftObservation
import Langlands.Global.AdelicMonicCenterOperatorAuxiliaryParameter
import Langlands.Global.AdelicLeviCenterOperatorAlgebra
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.StandardChamberWeylRealization

/-! # Generic centre operators separating two relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions ArthurParabolicSpaces Langlands.Analysis.Meromorphic
  Algebra.EnvelopingCharacterShift StandardParabolicFamily.NestedLeviParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {I₁ I₂ J : StandardIndex F G i ν}

local notation "famS" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

variable (t₁ : StandardParabolicFamily.NestedLeviParabolic (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν) I₁ J)
  (t₂ : StandardParabolicFamily.NestedLeviParabolic (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν) I₂ J)
  (h₁ : I₁ ≤ J) (h₂ : I₂ ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₁ : IsIwasawaCompact ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).p I₁) K)
  (hK₂ : IsIwasawaCompact ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).p I₂) K)
  (hKJ : IsIwasawaCompact ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsG : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "GA" => AdelicGroupPoints F G
local notation "M" => (famS).M J
local notation "Q" => (famS).P J
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "lev" => map F M G ((famS).l J ≫ (famS).p J)
local notation "hst" => (famS).leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hst
local notation "hcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "L" => AdelicComplexLieAlgebra F M hst
local notation "Z" => AdelicEnvelopingCenter F M hst
local notation "ρ" => halfModulusParameter F Q
local notation "V" => InfinitePlotSmoothFunctions F M
local notation "Λ(" I ")" => ComplexCharacterParameter F ((famS).P I)
local notation "Λℝ(" I ")" => RealCharacterParameter F ((famS).P I)
local notation "low" => (famS).intrinsicStandardFamily J
local notation "A₁" => (famS).intrinsicStandardIndex J I₁ h₁
local notation "A₂" => (famS).intrinsicStandardIndex J I₂ h₂
local notation "t₁₀" => t₁.intrinsicPresentation h₁
local notation "t₂₀" => t₂.intrinsicPresentation h₂
local notation "res₁" => parameterRestrict (F := F) (t₁₀).ambientParabolicHom
local notation "res₂" => parameterRestrict (F := F) (t₂₀).ambientParabolicHom
local notation "monic[" n "," z "," κ "]" => (κ ^ n • (1 : Z) + ∑ j : Fin n, κ ^ j.val • z j)
local notation "act" => plotSmoothCenterAction F M hst hcM
local notation "adj" => adelicCenterAdjoint hst
local notation "δ" => fun lam : Λ(J) =>
  plotSmoothCharacterDifferential F M hst (leviParameterCharacter F ((famS).l J) lam)

private local instance : IsAffineHom (M).X.hom := ((famS).isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance : IsAffine (M).X.left := (famS).affineM J
private local instance : LocallyOfFiniteType (M).X.hom := (famS).finiteTypeM J

/-- In general position, one operator kills the relative series from the proper
parabolic, and its Hermitian adjoint fixes the other series after the height twist
that makes the outer split exponents conjugate negatives. -/
def RelativeEisensteinGenericCentreOperatorsStatement : Prop :=
  I₁ < J → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ (φ₁ φ₂ : GA → ℂ),
    IsSquareIntegrableInducedForm K hK₁.isCompact rho hsG hcG ((famS).p I₁) ((famS).iU I₁) ((famS).l I₁) φ₁ →
    IsSquareIntegrableInducedForm K hK₂.isCompact rho hsG hcG ((famS).p I₂) ((famS).iU I₂) ((famS).l I₂) φ₂ →
    ∀ (E₁ : Λ(I₁) → GA → ℂ) (D₁ : Set Λ(I₁)) (E₂ : Λ(I₂) → GA → ℂ) (D₂ : Set Λ(I₂)),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₁ lam g) D₁) →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₂ lam g) D₂) →
      (∃ R : ℝ, ∀ lam, t₁.IsIntrinsicRegularParameter h₁ R lam →
        E₁ lam = t₁.relativeEisensteinSeries (hK₁.parameterTwist φ₁ lam)) →
      (∃ R : ℝ, ∀ lam, t₂.IsIntrinsicRegularParameter h₂ R lam →
        E₂ lam = t₂.relativeEisensteinSeries (hK₂.parameterTwist φ₂ lam)) →
      ∀ {n₁ n₂ : ℕ} (e₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] Λℝ(I₁)) (e₂ : (Fin n₂ → ℝ) ≃ₗ[ℝ] Λℝ(I₂)),
      let Y := equalAmbientParameterSubmodule i ν I₁.val I₂.val e₁ e₂
      ∃ S : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)), IsClosed S ∧ (Y : Set _) ⊆ closure ((Y : Set _) \ S) ∧
        ∀ y ∉ S,
          let lam₁ := imaginaryParameter F ((famS).P I₁) (e₁ y.1)
          let lam₂ := imaginaryParameter F ((famS).P I₂) (e₂ y.2)
          lam₁ ∈ D₁ → lam₂ ∈ D₂ →
          let x₁ := (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + lam₁)
          let x₂ := (famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂) + lam₂)
          let E₂' := hKJ.parameterTwist (E₂ lam₂) (-parameterConj F Q x₁ - x₂)
          ∃ z : Z,
            (∀ g : GA, ∃ hb : (fun b : M∞ => E₁ lam₁ (lev (ofInfinite F M b) * g)) ∈ V,
              (act z ⟨_, hb⟩).val 1 = 0) ∧
            ∀ g : GA, ∃ hb : (fun b : M∞ => E₂' (lev (ofInfinite F M b) * g)) ∈ V,
              (act (adj z) ⟨_, hb⟩).val 1 = E₂' g

set_option maxHeartbeats 8500000 in
omit [Mono i.hom.hom.left] in
theorem relativeEisensteinGenericCentreOperators :
    RelativeEisensteinGenericCentreOperatorsStatement hG hi hν t₁ t₂ h₁ h₂ hK₁ hK₂ hKJ rho hsG := by
  classical
  intro hproper hρ hmax φ₁ φ₂ hφ₁ hφ₂ E₁ D₁ E₂ D₂ hE₁ hE₂ hReg₁ hReg₂ n₁ n₂ e₁ e₂
  have hN := StandardParabolicFamily.positive_matrixRank_of_proper_nestedParabolic
    (fam := (famS)) rho hproper hρ
  let : IsAffine ((low).P A₁).X.left := (low).affineP A₁
  let : LocallyOfFiniteType ((low).P A₁).X.hom := (low).finiteTypeP A₁
  let : IsAffine ((low).M A₁).X.left := (low).affineM A₁
  let : LocallyOfFiniteType ((low).M A₁).X.hom := (low).finiteTypeM A₁
  let : IsAffine (t₁₀).P.X.left := (low).affineP A₁
  let : LocallyOfFiniteType (t₁₀).P.X.hom := (low).finiteTypeP A₁
  let r₁ := intrinsicRootPresentation (fam := (famS)) h₁
  let r₂ := intrinsicRootPresentation (fam := (famS)) h₂
  let : Mono r₁.data.i.hom.hom.left := (low).mono_i
  let : Mono r₂.data.i.hom.hom.left := (low).mono_i
  let : Fintype (relativeWeylGroup r₁.data.i) :=
    @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  let : Fintype (relativeWeylGroup r₂.data.i) :=
    @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  let : Mono (CommGroupScheme.groupHom r₁.data.f).hom.hom.left := r₁.mono_groupHom_f
  let : Mono (CommGroupScheme.groupHom r₂.data.f).hom.hom.left := r₂.mono_groupHom_f
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hst
  let := smoothLieGroup F M hst
  let : LieGroup 𝓘(ℝ, smoothModel F ((famS).leviDim J)) (minSmoothness ℝ 3) M∞ :=
    LieGroup.of_le (n := ∞) (by simp)
  let hA₁ := ((low).isCompatible A₁).splitComponent.1.1.1
  let hA₂ := ((low).isCompatible A₂).splitComponent.1.1.1
  let hT := (low).maximalSplit.isSplitSubtorus.1
  let mHom := (famS).l J ≫ (famS).p J
  let rhoM := rho.restrict mHom
  have hrhoM : IsClosedSubgroup rhoM :=
    (((famS).isCompatible J).levi.isClosedSubgroup.comp ((famS).isCompatible J).parabolic.isClosedSubgroup).comp hρ
  obtain ⟨K₁, hbot₁, _, hLevi₁, b₁, a₁, k₁, v₁, S₁, U₁, f₁, hv₁, hS₁, hSreg₁, hU₁, hSlice₁⟩ :=
    t₁.relativeEisensteinReferenceSlices h₁ hK₁ rho hsG hN hρ hmax φ₁ hφ₁ E₁ D₁ hE₁ hReg₁
  obtain ⟨K₂, hbot₂, _, hLevi₂, b₂, a₂, k₂, v₂, S₂, U₂, f₂, hv₂, hS₂, hSreg₂, hU₂, hSlice₂⟩ :=
    t₂.relativeEisensteinReferenceSlices h₂ hK₂ rho hsG hN hρ hmax φ₂ hφ₂ E₂ D₂ hE₂ hReg₂
  let hKM₁ := t₁.intrinsicPresentation_isIwasawaCompact h₁ hbot₁ (hLevi₁ J)
  let hKM₂ := t₂.intrinsicPresentation_isIwasawaCompact h₂ hbot₂ (hLevi₂ J)
  let B₁ := Sigma (fun j : Fin a₁ => Fin (k₁ j))
  let B₂ := Sigma (fun j : Fin a₂ => Fin (k₂ j))
  have hmul₁ := (low).isIso_subgroupMultiplication_levi_radical A₁
  obtain ⟨C, k, z₀, hC, hMonic⟩ := finiteContinuedEisensteinCenterEquation ((low).iU A₁)
    r₁ hA₁ hT hKM₁ rhoM hst hcM ((low).leviSmooth A₁) (low).connectedReductive
    ((t₁₀).proper hproper) ((low).isUnipotentRadical A₁) hmul₁ hN hrhoM (hLevi₁ J)
    (I := B₁) (fun j => v₁ j.1 j.2) (fun j => hv₁ j.1 j.2)
    (fun j => S₁ j.1 j.2) (fun j => U₁ j.1 j.2) (fun j => hS₁ j.1 j.2) (fun j => hSreg₁ j.1 j.2)
  obtain ⟨B, _, _, _, q, hq, hPower⟩ := finiteEisensteinCenterQuotients (low) A₂
    r₂ hA₂ hT hKM₂ rhoM hst hcM hN hrhoM (hLevi₂ J)
    (I := B₂) (fun j => v₂ j.1 j.2) (fun j => hv₂ j.1 j.2)
    (fun j => S₂ j.1 j.2) (fun j => U₂ j.1 j.2) (fun j => hS₂ j.1 j.2) (fun j => hSreg₂ j.1 j.2)
  let X₁ := Fin n₁ → ℝ
  let X₂ := Fin n₂ → ℝ
  let im₁ : X₁ →ₗ[ℝ] Λ(I₁) := (imaginaryParameter F ((famS).P I₁)).comp e₁.toLinearMap
  let im₂ : X₂ →ₗ[ℝ] Λ(I₂) := (imaginaryParameter F ((famS).P I₂)).comp e₂.toLinearMap
  let Y := equalAmbientParameterSubmodule i ν I₁.val I₂.val e₁ e₂
  change ∃ S : Set (X₁ × X₂), IsClosed S ∧ (Y : Set _) ⊆ closure ((Y : Set _) \ S) ∧ _
  obtain ⟨v, hv, hvr⟩ := (t₁₀).relativeEisensteinModulusDirection
  let v₀ := e₁.symm v
  have hvr₀ : (famS).nestedSplitParameter h₁ (imaginaryParameter F ((famS).P I₁) v) = 0 :=
    t₁.relativeEisensteinModulusCentralRestriction h₁ v hvr
  have hvY : (v₀, (0 : X₂)) ∈ Y := by
    change restrictToTorus F i ν I₁.val (e₁ v₀) -
      restrictToTorus F i ν I₂.val (e₂ 0) ∈ relativeRootSpanReal i
    have h0 : restrictToTorus F i ν I₂.val (e₂ 0) = 0 :=
      (congrArg (restrictToTorus F i ν I₂.val) e₂.map_zero).trans (LinearMap.map_zero _)
    rw [h0, sub_zero]
    simp only [v₀, e₁.apply_symm_apply, restrictToTorus, torusToParabolic_eq_leviTorusHom_comp]
    exact hv
  have hline (y : X₁ × X₂) (hy : y ∈ Y) (t : ℝ) : (y.1 + t • v₀, y.2) ∈ Y := by
    convert Y.add_mem hy (Y.smul_mem t hvY) using 1
    exact Prod.ext rfl (by simp)
  let κ₀ := complexParameterPairing F (t₁₀).P (halfModulusParameter F (t₁₀).P) C
  let κLin : X₁ →ₗ[ℝ] ℂ :=
    (((LinearMap.applyₗ (R := ℝ) (M₂ := ℂ) C).comp
      ((complexParameterPairing F (t₁₀).P).restrictScalars ℝ)).comp ((res₁).restrictScalars ℝ)).comp im₁
  have hκv : κLin v₀ ≠ 0 := by
    change complexParameterPairing F (t₁₀).P (res₁ (imaginaryParameter F ((famS).P I₁) (e₁ v₀))) C ≠ 0
    rw [e₁.apply_symm_apply, (t₁₀).ambientParabolicHom_imaginaryParameter, hvr,
      ConstantTermDecay.complexParameterPairing_imaginaryParameter, parabolicModulusRealParameter,
      realParameterPairing_tmul, one_mul]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne')
  let κ : X₁ →L[ℝ] ℂ := (Complex.conjAe.toLinearMap.comp κLin).toContinuousLinearMap
  have hκ : κ v₀ ≠ 0 := by
    change (starRingEnd ℂ) (κLin v₀) ≠ 0
    exact fun h => hκv ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  let x₁ (x : X₁) := (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + im₁ x)
  let x₂ (x : X₂) := (famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂) + im₂ x)
  obtain ⟨m, ⟨eQ⟩⟩ := exists_complexParameterEquiv hG ((famS).isCompatible J).parabolic
  let X₀ := Fin m → ℂ
  let c : X₁ → X₀ := fun x => eQ.symm (x₁ x)
  have hcont : Continuous c := by
    let cLin := (eQ.symm.toLinearMap.restrictScalars ℝ).comp
      (((famS).nestedSplitParameter h₁).restrictScalars ℝ |>.comp im₁)
    have hc : c = fun x => eQ.symm ((famS).nestedSplitParameter h₁
        (halfModulusParameter F ((famS).P I₁))) + cLin x := by
      funext x
      change eQ.symm ((famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + im₁ x)) = _
      rw [LinearMap.map_add, LinearEquiv.map_add]
      rfl
    rw [hc]
    exact continuous_const.add cLin.continuous_of_finiteDimensional
  have hconst (y : X₁ × X₂) (_ : y ∈ Y) (t : ℝ) : c (y.1 + t • v₀) = c y.1 := by
    change eQ.symm (x₁ (y.1 + t • v₀)) = eQ.symm (x₁ y.1)
    congr 1
    have hv₀ : im₁ v₀ = imaginaryParameter F ((famS).P I₁) v := by
      change imaginaryParameter F ((famS).P I₁) (e₁ (e₁.symm v)) = _
      rw [e₁.apply_symm_apply]
    let Lc : X₁ →ₗ[ℝ] Λ(J) := (((famS).nestedSplitParameter h₁).restrictScalars ℝ).comp im₁
    have hL : Lc v₀ = 0 := by
      change (famS).nestedSplitParameter h₁ (im₁ v₀) = 0
      rw [hv₀]
      exact hvr₀
    have hLt : Lc (y.1 + t • v₀) = Lc y.1 := by
      rw [LinearMap.map_add, LinearMap.map_smul, hL, smul_zero, add_zero]
    change (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + im₁ (y.1 + t • v₀)) =
      (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + im₁ y.1)
    rw [LinearMap.map_add, LinearMap.map_add ((famS).nestedSplitParameter h₁)]
    exact congrArg (fun w => (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁)) + w) hLt
  let hbr (lam : Λ(J)) : ∀ X Y : L, δ lam ⁅X, Y⁆ = 0 :=
    (famS).leviParameterCharacter_differential_lie_eq_zero J lam
  let shift (lam : Λ(J)) : Z →ₐ[ℂ] Z := centerShift (δ lam) (hbr lam)
  let invShift (lam : Λ(J)) : Z →ₐ[ℂ] Z :=
    centerShift (-δ lam) (neg_lie_eq_zero (δ lam) (hbr lam))
  let eta (s : X₀ × X₂) := -parameterConj F Q (eQ s.1) - x₂ s.2
  let q' (s : X₀ × X₂) : Z →ₐ[ℂ] B := (q (res₂ (im₂ s.2))).comp (shift (ρ + eta s))
  obtain ⟨δ₀, hδ₀⟩ := adelicParameterCharacterDifferential F M Q
    ((famS).isCompatible J).levi.isConnectedReductive hst ((famS).l J)
  have hObserve (a : Z) (ℓ : B →ₗ[ℂ] ℂ) : Continuous fun s => ℓ (q' s a) := by
    have hχ (X : L) : Continuous fun s : X₀ × X₂ => δ (ρ + eta s) X := by
      let D := (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) X).comp δ₀
      let l₁ := (D.restrictScalars ℝ).comp ((parameterConj F Q).comp (eQ.toLinearMap.restrictScalars ℝ))
      let l₂ := (((D.comp ((famS).nestedSplitParameter h₂)).restrictScalars ℝ).comp im₂)
      have h1 : Continuous fun s : X₀ × X₂ => l₁ s.1 :=
        l₁.continuous_of_finiteDimensional.comp continuous_fst
      have h2 : Continuous fun s : X₀ × X₂ => l₂ s.2 :=
        l₂.continuous_of_finiteDimensional.comp continuous_snd
      have h3 : Continuous fun s : X₀ × X₂ =>
          D ρ + (-l₁ s.1 - (D ((famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂))) +
            l₂ s.2)) :=
        continuous_const.add (h1.neg.sub (continuous_const.add h2))
      simp_rw [← hδ₀]
      change Continuous (fun s : X₀ × X₂ => D (ρ + eta s))
      refine h3.congr fun s => ?_
      simp only [eta, x₂, map_add, map_sub, map_neg]
      rfl
    have hq' (a : Z) : Continuous fun s : X₀ × X₂ => ℓ (q (res₂ (im₂ s.2)) a) := by
      apply hq
      intro L'
      exact ((L'.comp (((res₂).restrictScalars ℝ).comp im₂)).continuous_of_finiteDimensional).comp continuous_snd
    exact continuous_movingCenterShift_observation (fun s : X₀ × X₂ => δ (ρ + eta s))
      (fun s => hbr (ρ + eta s)) hχ (fun s => (q (res₂ (im₂ s.2))).toLinearMap) ℓ hq' a
  let z' : Fin k → Z := fun j => adj (invShift ρ (z₀ j))
  obtain ⟨S, hSc, hSd, hSep⟩ := exists_closed_exception_of_monic_center_operator_with_auxiliary
    (Y : Set _) v₀ hline c hcont hconst ((starRingEnd ℂ) κ₀) κ hκ z' q' (fun j => hObserve (z' j))
  let W₁ := im₁ ⁻¹' (⋂ j, ⋂ a, res₁ ⁻¹' U₁ j a)
  let W₂ := im₂ ⁻¹' (⋂ j, ⋂ a, res₂ ⁻¹' U₂ j a)
  let O := W₁ ×ˢ W₂
  have hOo : IsOpen O := (hU₁ e₁).1.prod (hU₂ e₂).1
  have hOd : Dense (Subtype.val ⁻¹' O : Set Y) :=
    dense_restrict_equalAmbientParameterProduct i ν hG hi I₁.val I₂.val e₁ e₂ W₁ W₂
      (hU₁ e₁).1 (hU₁ e₁).2 (hU₂ e₂).1 (hU₂ e₂).2
  have hSrel : Dense (Subtype.val ⁻¹' Sᶜ : Set Y) := by
    intro x
    rw [closure_subtype, show Subtype.val '' (Subtype.val ⁻¹' Sᶜ : Set Y) = (Y : Set _) \ S by
      ext y
      simp [and_comm]]
    exact hSd x.2
  refine ⟨S ∪ Oᶜ, hSc.union hOo.isClosed_compl, ?_, ?_⟩
  · intro y hy
    refine closure_mono ?_ (closure_subtype.mp (hSrel.inter_of_isOpen_right hOd
      (hOo.preimage continuous_subtype_val) ⟨y, hy⟩))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, fun hz => hz.elim hx.1 (fun hn => hn hx.2)⟩
  · intro y hy
    dsimp only
    intro hy₁ hy₂
    have hyS : y ∉ S := fun h => hy (Or.inl h)
    have hyO : y ∈ O := by
      by_contra hn
      exact hy (Or.inr hn)
    let s₁ := im₁ y.1
    let s₂ := im₂ y.2
    let eta₂ := eta (c y.1, y.2)
    have heta₂ : eta₂ = -parameterConj F Q (x₁ y.1) - x₂ y.2 := by
      simp only [eta₂, eta, c, eQ.apply_symm_apply]
    let ν₁ : ComplexCharacterParameter F ((low).P A₁) := res₁ s₁
    let ν₂ := res₂ s₂
    have hν₁ : ν₁ ∈ ⋂ j : B₁, U₁ j.1 j.2 := by
      exact mem_iInter.mpr fun j => mem_iInter.mp (mem_iInter.mp hyO.1 j.1) j.2
    have hν₂ : ν₂ ∈ ⋂ j : B₂, U₂ j.1 j.2 := by
      exact mem_iInter.mpr fun j => mem_iInter.mp (mem_iInter.mp hyO.2 j.1) j.2
    let κ₁ := complexParameterPairing F ((low).P A₁) (halfModulusParameter F ((low).P A₁) + ν₁) C
    let p₁ := invShift ρ (monic[k, z₀, κ₁])
    have hκ₁ : (starRingEnd ℂ) κ₁ = (starRingEnd ℂ) κ₀ + κ y.1 := by
      change (starRingEnd ℂ) (complexParameterPairing F (t₁₀).P
        (halfModulusParameter F (t₁₀).P + res₁ s₁) C) =
        (starRingEnd ℂ) κ₀ + (starRingEnd ℂ) (κLin y.1)
      rw [map_add, LinearMap.add_apply, map_add]
      rfl
    have hAdjP : adj p₁ = monic[k, z', (starRingEnd ℂ) κ₁] := by
      have hp : p₁ = monic[k, fun j => invShift ρ (z₀ j), κ₁] := by
        simp only [p₁, map_add, map_sum, map_smul, map_one]
      rw [hp]
      exact adelicCenterAdjoint_monic hst (fun j => invShift ρ (z₀ j)) κ₁
    obtain ⟨w₀, hw₀⟩ := hSep y hyS
    have hUnit : q ν₂ (shift (ρ + eta₂) (adj p₁ * w₀)) = 1 := by
      rw [hAdjP, hκ₁]
      exact hw₀
    obtain ⟨w₁, hw₁⟩ := (hPower ν₂ hν₂).2 _ hUnit
    let w := w₀ * invShift (ρ + eta₂) w₁
    let z := adj w * p₁
    have hP₁ : shift ρ p₁ = monic[k, z₀, κ₁] := centerShift_apply_neg_shift _ _ _
    have hFix : shift (ρ + eta₂) (adj z) = shift (ρ + eta₂) (adj p₁ * w₀) * w₁ := by
      change shift (ρ + eta₂) (adj (adj w * p₁)) = _
      rw [adelicCenterAdjoint_mul, adelicCenterAdjoint_involutive]
      change shift (ρ + eta₂) (adj p₁ * (w₀ * invShift (ρ + eta₂) w₁)) = _
      rw [← mul_assoc, map_mul, show shift (ρ + eta₂) (invShift (ρ + eta₂) w₁) = w₁ from
        centerShift_apply_neg_shift _ _ _]
    have hKill : ∀ j : B₁, ∀ b hb,
        act (shift ρ z) ⟨functionInfiniteSlice F M (S₁ j.1 j.2 ν₁) b, hb⟩ = 0 := by
      intro j b hb
      change act (shift ρ (adj w * p₁)) _ = _
      rw [map_mul, hP₁, map_mul, Module.End.mul_apply, (hMonic ν₁ hν₁).2 j b hb, map_zero]
    have hExp₁ := hSlice₁ s₁ (show s₁ ∈ D₁ ∩ ⋂ j, ⋂ a, res₁ ⁻¹' U₁ j a from ⟨hy₁, hyO.1⟩)
    have hExp₂ := hSlice₂ s₂ (show s₂ ∈ D₂ ∩ ⋂ j, ⋂ a, res₂ ⁻¹' U₂ j a from ⟨hy₂, hyO.2⟩)
    have hActual₁ := (famS).relativeLeviSliceCenterAction J hKJ ((famS).isIwasawaCompact_of_bot hbot₁ J)
      (I := B₁) b₁ (E₁ s₁) (fun j => S₁ j.1 j.2 ν₁) (fun k j => f₁ s₁ k j.1 j.2)
      (hMonic ν₁ hν₁).1 (fun u m k => by simpa only [B₁, ν₁, Fintype.sum_sigma] using hExp₁ u m k)
      0 z 0 (by simpa only [add_zero, zero_smul] using hKill)
    have hActual₂ := (famS).relativeLeviSliceCenterAction J hKJ ((famS).isIwasawaCompact_of_bot hbot₂ J)
      (I := B₂) b₂ (E₂ s₂) (fun j => S₂ j.1 j.2 ν₂) (fun k j => f₂ s₂ k j.1 j.2)
      (hPower ν₂ hν₂).1 (fun u m k => by simpa only [B₂, ν₂, Fintype.sum_sigma] using hExp₂ u m k)
      eta₂ (adj z) 1 (by simpa only [← hFix, one_smul] using hw₁)
    have hZero : hKJ.parameterTwist (E₁ s₁) 0 = E₁ s₁ := by
      funext g
      simp only [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower, map_zero,
        LinearMap.zero_apply, Complex.exp_zero, mul_one]
    have hact (a : Z) (u : V) : act a u = plotSmoothEnvelopingAction F M hst hcM (a : _) u := rfl
    have hs₁ : imaginaryParameter F ((famS).P I₁) (e₁ y.1) = s₁ := rfl
    have hs₂ : imaginaryParameter F ((famS).P I₂) (e₂ y.2) = s₂ := rfl
    have hx₁ : (famS).nestedSplitParameter h₁ (halfModulusParameter F ((famS).P I₁) + s₁) = x₁ y.1 := rfl
    have hx₂ : (famS).nestedSplitParameter h₂ (halfModulusParameter F ((famS).P I₂) + s₂) = x₂ y.2 := rfl
    simp only [hs₁, hs₂, hx₁, hx₂, ← heta₂, hact]
    simp only [hZero, zero_mul] at hActual₁
    simp only [one_mul] at hActual₂
    exact ⟨z, hActual₁, hActual₂⟩

end Langlands.Global
