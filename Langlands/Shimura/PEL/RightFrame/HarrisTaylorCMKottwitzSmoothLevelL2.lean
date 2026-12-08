import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzOrbitSmoothLift
import Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions

/-! # The Hilbert realization of the smooth level space -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open NumberField MeasureTheory Set Filter
open Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Forms" => D.rationalCharacterFunctions C z χ₊
local notation "πf" => D.rationalCharacterFiniteAction C z χ₊

private def smoothSectionFunction (φ : Forms) (a : H) : ℂ :=
  ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1 (a.1.val, a.2)

omit [Module.Finite ℚ A] in
theorem smoothCharacter_scalar (φ : Forms) (r : positiveRealScalars) (a : D.AdelicPoints) :
    φ.1.1 (a.1 * scalarPoint σ r.val, a.2) = (χ₊ r : ℂ) * φ.1.1 a := by
  have hr := congrArg (fun v : D.rationalSmoothFunctions => v.val a) (φ.prop r)
  change (D.realTranslation (scalarPoint σ r.val) (D.rationalToSmooth φ.1)).val a =
    (χ₊ r : ℂ) * φ.1.1 a at hr
  rwa [D.realTranslation_apply_coe] at hr

omit [Module.Finite ℚ A] in
private theorem smoothSectionFunction_reconstruct (φ : Forms) (a : D.AdelicPoints) :
    (inverseAdelicScaleCharacter σ χ a : ℂ) *
      smoothSectionFunction D C χ φ (D.normalizedAdelicProjection a) = φ.1.1 a := by
  obtain ⟨g, k⟩ := a
  let r : positiveRealScalars := ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩
  have hr := smoothCharacter_scalar D C χ φ r ((normalized σ g).val, k)
  have hcomm := (Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ g)).prop) (normalized σ g).val
  change (normalized σ g).val * scalarPoint σ (scale σ g) =
    scalarPoint σ (scale σ g) * (normalized σ g).val at hcomm
  change φ.1.1 ((normalized σ g).val * scalarPoint σ (scale σ g), k) = _ at hr
  rw [hcomm, scalarPoint_mul_normalized, D.kottwitzPositiveScalarCharacter_apply] at hr
  change (((χ (scalarCentral σ (scale σ g)))⁻¹ * finiteScaleCharacter σ χ k : ℂˣ) : ℂ) *
    (((finiteScaleCharacter σ χ k)⁻¹ : ℂˣ).val * φ.1.1 ((normalized σ g).val, k)) = _
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel_right]
  exact hr.symm

private theorem smoothSectionFunction_invariant (φ : Forms) (r : Λ) (a : H) :
    smoothSectionFunction D C χ φ (r.val * a) = smoothSectionFunction D C χ φ a := by
  obtain ⟨γ, hγ⟩ := r.prop
  let b : D.AdelicPoints := (a.1.val, a.2)
  have hsection : D.normalizedAdelicProjection b = a := by
    change (normalized σ a.1.val, a.2) = (a.1, a.2)
    have h := normalized_scalarPoint_mul_normOne σ 1 a.1
    change normalized σ (scalarPoint σ 1 * a.1.val) = a.1 at h
    rw [map_one, one_mul] at h
    exact Prod.ext h rfl
  have hdiag : D.normalizedAdelicProjection (D.rationalDiagonal γ) = r.val := hγ
  have hchar := inverseAdelicScaleCharacter_diagonal σ χ γ
  change inverseAdelicScaleCharacter σ χ (D.rationalDiagonal γ) = 1 at hchar
  have hinv : φ.1.1 (D.rationalDiagonal γ * b) = φ.1.1 b := D.rationalToSmooth_mem φ.1 γ b
  have h := smoothSectionFunction_reconstruct D C χ φ (D.rationalDiagonal γ * b)
  rw [map_mul, hchar, one_mul, map_mul, hdiag, hsection, hinv] at h
  have h' := smoothSectionFunction_reconstruct D C χ φ b
  rw [hsection] at h'
  exact mul_left_cancel₀ (inverseAdelicScaleCharacter σ χ b).ne_zero (h.trans h'.symm)

/-- Normalize the real coordinate and remove the finite scale factor before
descending a smooth fixed-character form to the rational quotient. -/
def smoothCharacterQuotient : Forms →ₗ[ℂ] (Q → ℂ) where
  toFun φ := descend Λ (smoothSectionFunction D C χ φ) (smoothSectionFunction_invariant D C χ φ)
  map_add' φ ψ := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact mul_add _ _ _
  map_smul' c φ := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact mul_left_comm _ _ _

theorem smoothCharacterQuotient_mk (φ : Forms) (a : H) :
    smoothCharacterQuotient D C χ φ (Quotient.mk _ a) =
      ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1 (a.1.val, a.2) := rfl

theorem adelicFunctionOfQuotient_smoothCharacterQuotient (φ : Forms) :
    adelicFunctionOfQuotient D χ (smoothCharacterQuotient D C χ φ) = φ.1.1 :=
  funext (smoothSectionFunction_reconstruct D C χ φ)

theorem smoothCharacterQuotient_injective :
    Function.Injective (smoothCharacterQuotient D C χ) := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  exact (adelicFunctionOfQuotient_smoothCharacterQuotient D C χ φ).symm.trans
    ((congrArg (adelicFunctionOfQuotient D χ) h).trans
      (adelicFunctionOfQuotient_smoothCharacterQuotient D C χ ψ))

variable (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))

local notation "Level" => Langlands.fixedVectors (R := ℂ) (V := Forms) πf J.toSubgroup

omit [Module.Finite ℚ A] in
theorem smoothLevel_fixed (φ : Level) (k : J) (a : D.AdelicPoints) :
    φ.1.1.1 (a.1, a.2 * k.val) = φ.1.1.1 a := by
  have h := congrArg (fun v : Forms => v.1.1 a) (φ.prop k)
  change (D.finiteTranslation k.val (D.rationalToSmooth φ.1.1)).val a = φ.1.1.1 a at h
  rwa [D.finiteTranslation_apply_coe] at h

include hJ in
theorem continuous_smoothLevelQuotient (φ : Level) :
    Continuous (smoothCharacterQuotient D C χ φ.val) := by
  apply (leftQuotient_isOpenQuotientMap Λ).continuous_comp_iff.mp
  change Continuous (smoothSectionFunction D C χ φ.val)
  apply continuous_iff_continuousAt.mpr
  intro a
  have hs : Continuous (fun t => φ.1.1.1 (t, a.2)) :=
    continuous_of_isSmoothReal σ (((D.mem_rationalSmoothFunctions_iff φ.1.1.1).mp φ.1.1.prop).1 a.2)
  have hfst : Continuous (fun b : H => b.1.val) := continuous_subtype_val.comp continuous_fst
  have hcont : Continuous (fun b : H =>
      ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1.1 (b.1.val, a.2)) :=
    continuous_const.mul (hs.comp hfst)
  apply hcont.continuousAt.congr
  have hopen : IsOpen {b : H | a.2⁻¹ * b.2 ∈ J} :=
    J.isOpen.preimage (continuous_const.mul continuous_snd)
  have ha : a ∈ {b : H | a.2⁻¹ * b.2 ∈ J} := by
    change a.2⁻¹ * a.2 ∈ J
    rw [inv_mul_cancel]
    exact J.one_mem
  filter_upwards [hopen.mem_nhds ha] with b hb
  have hfixed := smoothLevel_fixed D C χ J φ ⟨a.2⁻¹ * b.2, hb⟩ (b.1.val, a.2)
  change φ.1.1.1 (b.1.val, a.2 * (a.2⁻¹ * b.2)) = _ at hfixed
  rw [mul_inv_cancel_left] at hfixed
  have hchar : finiteScaleCharacter σ χ b.2 = finiteScaleCharacter σ χ a.2 := by
    have h := finiteScaleCharacter_eq_one_of_mem_compact σ χ J.toSubgroup hJ hb
    calc
      _ = finiteScaleCharacter σ χ (a.2 * (a.2⁻¹ * b.2)) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, h, mul_one]
  change _ = ((finiteScaleCharacter σ χ b.2)⁻¹ : ℂˣ).val * φ.1.1.1 (b.1.val, b.2)
  rw [hfixed, hchar]

/-- The normalized quotient function of a form in the smooth level space is continuous. -/
def smoothLevelContinuousQuotient : Level →ₗ[ℂ] C(Q, ℂ) where
  toFun φ := ⟨smoothCharacterQuotient D C χ φ.val, continuous_smoothLevelQuotient D C χ J hJ φ⟩
  map_add' φ ψ := ContinuousMap.ext fun q => congrFun ((smoothCharacterQuotient D C χ).map_add φ.val ψ.val) q
  map_smul' c φ := ContinuousMap.ext fun q => congrFun ((smoothCharacterQuotient D C χ).map_smul c φ.val) q

local notation "τ" => Langlands.QuotientIntegration.rightTranslate Λ

/-- A smooth lifted quotient function invariant at the finite level belongs to the
smooth fixed-character level space. -/
def smoothLevelOfQuotient (g : Q → ℂ) (hs : adelicFunctionOfQuotient D χ g ∈ D.smoothFunctions)
    (hg : ∀ k ∈ J, ∀ q, g (τ ((1, k) : H) q) = g q) : Level := by
  let v : D.rationalSmoothFunctions :=
    ⟨adelicFunctionOfQuotient D χ g, (D.mem_rationalSmoothFunctions_iff _).mpr
      ⟨hs, adelicFunctionOfQuotient_rational D χ g⟩⟩
  let φ : Forms := ⟨v, fun r => by
    apply Subtype.ext
    funext a
    change (D.realTranslation (scalarPoint σ r.val) (D.rationalToSmooth v)).val a = (χ₊ r : ℂ) * v.val a
    rw [D.realTranslation_apply_coe]
    exact adelicFunctionOfQuotient_scalar D χ g a r⟩
  refine ⟨φ, fun k => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change (D.finiteTranslation k.val (D.rationalToSmooth v)).val a = v.val a
  rw [D.finiteTranslation_apply_coe]
  exact adelicFunctionOfQuotient_finite_fixed D J χ hJ g a k.prop (hg k.val k.prop)

theorem smoothCharacterQuotient_smoothLevelOfQuotient (g : Q → ℂ)
    (hs : adelicFunctionOfQuotient D χ g ∈ D.smoothFunctions)
    (hg : ∀ k ∈ J, ∀ q, g (τ ((1, k) : H) q) = g q) :
    smoothCharacterQuotient D C χ (smoothLevelOfQuotient D C χ J hJ g hs hg).val = g := by
  funext q
  obtain ⟨a, rfl⟩ := Langlands.Global.LeftCosetSpace.mk_surjective Λ q
  let b : D.AdelicPoints := (a.1.val, a.2)
  have hsection : D.normalizedAdelicProjection b = a := by
    change (normalized σ a.1.val, a.2) = (a.1, a.2)
    have h := normalized_scalarPoint_mul_normOne σ 1 a.1
    change normalized σ (scalarPoint σ 1 * a.1.val) = a.1 at h
    rw [map_one, one_mul] at h
    exact Prod.ext h rfl
  change ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * adelicFunctionOfQuotient D χ g b =
    g (Langlands.Global.LeftCosetSpace.mk Λ a)
  rw [adelicFunctionOfQuotient, hsection, show b = (a.1.val, a.2) from rfl,
    inverseAdelicScaleCharacter_apply, scale_normOne]
  have h₁ : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  rw [h₁, map_one, inv_one, one_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]

/-- The \(L^2\) realization of the smooth level space. -/
def smoothLevelL2 : Level →ₗ[ℂ] Lp ℂ 2 ν :=
  (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp (smoothLevelContinuousQuotient D C χ J hJ)

theorem smoothLevelL2_coeFn (φ : Level) :
    (smoothLevelL2 D C χ J hJ ν φ : Q → ℂ) =ᵐ[ν] smoothCharacterQuotient D C χ φ.val :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) ν (smoothLevelContinuousQuotient D C χ J hJ φ)

theorem smoothLevelL2_injective [ν.IsOpenPosMeasure] :
    Function.Injective (smoothLevelL2 D C χ J hJ ν) := by
  intro φ ψ h
  apply Subtype.ext
  apply smoothCharacterQuotient_injective D C χ
  refine (Continuous.ae_eq_iff_eq ν (continuous_smoothLevelQuotient D C χ J hJ φ)
    (continuous_smoothLevelQuotient D C χ J hJ ψ)).mp ?_
  refine (smoothLevelL2_coeFn D C χ J hJ ν φ).symm.trans ?_
  rw [h]
  exact smoothLevelL2_coeFn D C χ J hJ ν ψ

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)

local notation "Δᵤ" => multiplierOneSliceMatrixSubgroup D C J

include hν in
/-- A level-fixed Hilbert class with smooth matrix representatives comes from the
smooth fixed-character level space. -/
theorem exists_smoothLevelL2_of_orbitRepresentatives (hχ : Continuous χ)
    (w : Lp ℂ 2 ν) (hw : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup)
    (g : C(Q, ℂ)) (hg : (g : Q → ℂ) =ᵐ[ν] w)
    (f : ∀ (x : Gf) (y : G₁), harrisUnitarySmoothQuotient n (E →+* ℝ) C.distinguished (Δᵤ x y))
    (hf : ∀ (x : Gf) (y : G₁) (u : U),
      g (Langlands.Global.LeftCosetSpace.mk Λ (y * u.val, x)) =
        (f x y).val (Langlands.Global.LeftCosetSpace.mk (Δᵤ x y) (harrisNormOneMultiplierOneChart D C u))) :
    ∃ φ : Level, smoothLevelL2 D C χ J hJ ν φ = w := by
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  have hfixed (k : Gf) (hk : k ∈ J) : ∀ q, g (τ ((1, k) : H) q) = g q := by
    let b : H := (1, k)
    have hq := quotientRightRegular_coeFn Λ ν hν.right_invariant b w
    have hbw : quotientRightRegular Λ ν hν.right_invariant b w = w := hw k hk
    rw [hbw] at hq
    have he := (hν.right_invariant b).quasiMeasurePreserving.ae_eq_comp hg
    have hpoint := (Continuous.ae_eq_iff_eq ν (g.continuous.comp (τ b).continuous)
      g.continuous).mp (he.trans (hq.symm.trans hg.symm))
    exact congrFun hpoint
  let φ := smoothLevelOfQuotient D C χ J hJ g
    (adelicFunctionOfQuotient_smooth D C J χ hχ g f hf) hfixed
  refine ⟨φ, Lp.ext ((smoothLevelL2_coeFn D C χ J hJ ν φ).trans ?_)⟩
  rw [smoothCharacterQuotient_smoothLevelOfQuotient]
  exact hg

end Langlands.Shimura.KottwitzGlobal
