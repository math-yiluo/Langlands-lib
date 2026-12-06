import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAdelicAction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction

/-! # Fixed-character automorphic forms on the Harris quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1024

open NumberField
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℝ" => (D.rationalInvolution).Points ℝ
local notation "Gf" => (D.rationalInvolution).FiniteAdelicPoints
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

/-- The inverse central character restricted to the positive real scalars. -/
def kottwitzPositiveScalarCharacter (χ : Subgroup.center Gℝ →* ℂˣ) :
    positiveRealScalars →* ℂˣ :=
  let e := (scalarPoint σ).comp positiveRealScalars.subtype
  (inverseAdelicScaleCharacter σ χ).comp ((MonoidHom.inl Gℝ Gf).comp e)

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
@[simp] theorem kottwitzPositiveScalarCharacter_apply (r : positiveRealScalars) :
    kottwitzPositiveScalarCharacter D χ r = (χ (scalarCentral σ r.val))⁻¹ :=
  (inverseAdelicScaleCharacter_apply_real σ χ (scalarPoint σ r.val)).trans
    (congrArg (fun t => (χ (scalarCentral σ t))⁻¹) (scale_scalarPoint σ r))

private abbrev quotientForms (χ : Subgroup.center Gℝ →* ℂˣ) :=
  D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C)
    (kottwitzPositiveScalarCharacter D χ)

local notation "Forms" => quotientForms D C χ

private def productProjection : D.AdelicPoints →* H :=
  ((normalizedHom σ).comp (MonoidHom.fst Gℝ Gf)).prod (MonoidHom.snd Gℝ Gf)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem productProjection_section (x : H) :
    productProjection D (x.1.val, x.2) = x := by
  have h := normalized_scalarPoint_mul_normOne σ (1 : positiveRealScalars) x.1
  change normalized σ (scalarPoint σ 1 * x.1.val) = x.1 at h
  rw [map_one, one_mul] at h
  exact Prod.ext h rfl

private def normalizedAutomorphicFunction (φ : Forms) (x : H) : ℂ :=
  ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val *
    (φ.val.val : D.AdelicPoints → ℂ) (x.1.val, x.2)

omit [Module.Finite ℚ A] in
private theorem normalizedAutomorphicFunction_reconstruct (φ : Forms) (a : D.AdelicPoints) :
    (inverseAdelicScaleCharacter σ χ a : ℂ) *
      normalizedAutomorphicFunction D C χ φ (productProjection D a) = φ.1.1 a := by
  rcases a with ⟨a, g⟩
  rw [inverseAdelicScaleCharacter_apply, normalizedAutomorphicFunction, ← mul_assoc, ← Units.val_mul]
  change (((χ (scalarCentral σ (scale σ a)))⁻¹ * finiteScaleCharacter σ χ g) *
    (finiteScaleCharacter σ χ g)⁻¹ : ℂˣ).val * φ.1.1 ((normalized σ a).val, g) = _
  rw [mul_inv_cancel_right]
  have h := D.automorphicCharacterNormOneRestriction_reconstruct C
    (D.kottwitzPositiveScalarCharacter χ) φ a g
  rw [kottwitzPositiveScalarCharacter_apply] at h
  exact h.symm

private theorem normalizedAutomorphicFunction_invariant (φ : Forms) (h : Λ) (x : H) :
    normalizedAutomorphicFunction D C χ φ (h.val * x) =
      normalizedAutomorphicFunction D C χ φ x := by
  obtain ⟨gRat, hgRat⟩ := h.property
  let a : D.AdelicPoints := (x.1.val, x.2)
  have hsection : productProjection D a = x := productProjection_section D x
  have hgRat' : productProjection D (D.rationalDiagonal gRat) = h.val := hgRat
  have hc : inverseAdelicScaleCharacter σ χ (D.rationalDiagonal gRat) = 1 :=
    inverseAdelicScaleCharacter_diagonal σ χ gRat
  obtain ⟨_, hφ, _⟩ := (D.mem_automorphicForms_iff C φ.1.1).mp φ.1.2
  have hrecon := normalizedAutomorphicFunction_reconstruct D C χ φ (D.rationalDiagonal gRat * a)
  rw [map_mul, hc, one_mul, map_mul, hgRat', hsection, hφ] at hrecon
  have hr := normalizedAutomorphicFunction_reconstruct D C χ φ a
  rw [hsection] at hr
  exact mul_left_cancel₀ (inverseAdelicScaleCharacter σ χ a).ne_zero (hrecon.trans hr.symm)

/-- Remove the finite scale factor from a fixed-character automorphic form and descend
its restriction to the rational left quotient. -/
def kottwitzAutomorphicQuotient : Forms →ₗ[ℂ] (LeftQuotient Λ → ℂ) where
  toFun φ := descend Λ (normalizedAutomorphicFunction D C χ φ)
    (normalizedAutomorphicFunction_invariant D C χ φ)
  map_add' φ ψ := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact mul_add _ _ _
  map_smul' c φ := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change _ * (c * φ.1.1 (x.1.val, x.2)) = c * (_ * φ.1.1 (x.1.val, x.2))
      exact mul_left_comm _ _ _

theorem kottwitzAutomorphicQuotient_mk (φ : Forms) (x : H) :
    D.kottwitzAutomorphicQuotient C χ φ (Quotient.mk _ x) =
      ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.1.1 (x.1.val, x.2) := rfl

theorem kottwitzAutomorphicQuotient_injective :
    Function.Injective (D.kottwitzAutomorphicQuotient C χ) := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  funext a
  rw [← normalizedAutomorphicFunction_reconstruct D C χ φ a,
    ← normalizedAutomorphicFunction_reconstruct D C χ ψ a]
  exact congrArg ((inverseAdelicScaleCharacter σ χ a : ℂ) * ·)
    (congrFun h (Quotient.mk _ (productProjection D a)))

theorem kottwitzAutomorphicQuotient_finite_translate (g : Gf) (φ : Forms)
    (q : LeftQuotient Λ) :
    D.kottwitzAutomorphicQuotient C χ
      (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C)
        (D.kottwitzPositiveScalarCharacter χ) g φ) q =
      (finiteScaleCharacter σ χ g : ℂ) *
        D.kottwitzAutomorphicQuotient C χ φ (rightTranslate Λ ((1, g) : H) q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    let y : H := (1, g)
    let xg : H := (x.1, x.2 * g)
    have hr := rightTranslate_mk Λ y x
    have hprod : x * y = xg := Prod.ext (mul_one _) rfl
    rw [hr, hprod, D.kottwitzAutomorphicQuotient_mk C χ _ x,
      D.kottwitzAutomorphicQuotient_mk C χ φ xg]
    have hφ := D.finiteTranslation_apply_coe g (D.automorphicToSmooth C φ.val) (x.1.val, x.2)
    change (D.automorphicFiniteAction C g φ.val).val (x.1.val, x.2) =
      φ.val.val (x.1.val, x.2 * g) at hφ
    change _ * (D.automorphicFiniteAction C g φ.val).val (x.1.val, x.2) = _
    rw [hφ]
    change ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.1.1 (x.1.val, x.2 * g) =
      (finiteScaleCharacter σ χ g : ℂ) *
        (((finiteScaleCharacter σ χ (x.2 * g))⁻¹ : ℂˣ).val *
          φ.1.1 (x.1.val, x.2 * g))
    rw [map_mul, ← mul_assoc, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]

end Langlands.Shimura.CentralSimpleUnitaryData
