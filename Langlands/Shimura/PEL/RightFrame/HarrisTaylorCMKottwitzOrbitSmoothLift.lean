import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicQuotient
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothRepresentatives
import Langlands.Shimura.Unitary.HarrisNormalizedAdelicQuotient

/-! # Smooth adelic lifts of real level-slice representatives -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open NumberField Set Topology NormedSpace
open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.Global.LeftCosetSpace
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

section MatrixCoordinates

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "Gᵤ" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "exp₁" => harrisUnitaryExp n I d

private theorem smoothQuotient_matrixModel_one (f : harrisUnitarySmoothQuotient n I d Δ) :
    ∃ (Ω : Set M) (F : M → ℂ), IsOpen Ω ∧ (1 : M) ∈ Ω ∧ ContDiffOn ℝ ∞ F Ω ∧
      ∀ a : Gᵤ, a.val.val ∈ Ω → f.val (mk Δ a) = F a.val.val := by
  let h : IsExpLieAlgebra Gᵤ 𝔤₀ :=
    isExpLieAlgebra_of_isClosed Gᵤ (isClosed_harrisUnitaryGroup n I d)
  let e := expPartialHomeomorph M
  let coord : M → 𝔤₀ := fun b => subspaceProj 𝔤₀ (e.symm b)
  let φ : 𝔤₀ → ℂ := fun Y => f.val (mk Δ (exp₁ Y))
  let _ := h.chartedSpace
  let _ := h.lieGroup ∞
  have hφ : ContDiff ℝ ∞ φ :=
    ((contMDiff_harrisUnitarySmoothQuotient_pullback Δ f).comp h.contMDiff_expG).contDiff
  have hcoord : ContDiffOn ℝ ∞ coord h.nhdOne :=
    (subspaceProj 𝔤₀).contDiff.comp_contDiffOn
      ((contDiffOn_expPartialHomeomorph_symm M).mono h.nhdOne_subset_target)
  refine ⟨h.nhdOne, φ ∘ coord, h.isOpen_nhdOne, h.one_mem_nhdOne,
    hφ.comp_contDiffOn hcoord, fun a ha => ?_⟩
  have hExp : exp₁ (coord a.val.val) = a := by
    apply Subtype.ext
    apply Units.ext
    change exp (subspaceProj 𝔤₀ (e.symm a.val.val) : M) = a.val.val
    rw [subspaceProj_of_mem (h.symm_mem_lie ha)]
    exact h.exp_symm ha
  change f.val (mk Δ a) = f.val (mk Δ (exp₁ (coord a.val.val)))
  rw [hExp]

end MatrixCoordinates

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "Gℝ" => D.rationalInvolution.Points ℝ
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ
local notation "e" => harrisNormOneMultiplierOneChart D C

variable (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "Δᵤ" => multiplierOneSliceMatrixSubgroup D C J

omit [Module.Finite ℚ A] in
set_option maxHeartbeats 1500000 in
/-- Smooth matrix-orbit formulas give a smooth section function at each finite coordinate. -/
theorem isSmoothOnNormOne_of_orbitRepresentatives
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1)
    (g : Q → ℂ) (f : ∀ (x : Gf) (y : G₁), harrisUnitarySmoothQuotient n I C.distinguished (Δᵤ x y))
    (hf : ∀ (x : Gf) (y : G₁) (u : U),
      g (mk Λ (y * u.val, x)) = (f x y).val (mk (Δᵤ x y) (e u))) (x : Gf) :
    IsSmoothOnNormOne σ (fun y => g (mk Λ (y, x))) := by
  intro d b y
  obtain ⟨Ω, Fm, hΩ, hΩ1, hFm, hloc⟩ := smoothQuotient_matrixModel_one (Δᵤ x y) (f x y)
  let coord : (Fin d → ℝ) →L[ℝ] M :=
    (((D.realMatrixEquiv C).toLinearMap.comp (LinearMap.mulLeft ℝ (y.val⁻¹).realElement)).comp
      b.symm.toLinearMap).toContinuousLinearMap
  let σR := AlgebraInvolution.baseChange σ ℝ
  let τ (z : Fin d → ℝ) := ℓ (b.symm z * σR (b.symm z))
  let bil := ((LinearMap.mul ℝ B).compr₂ ℓ).compl₁₂ b.symm.toLinearMap
    (σR.linear.comp b.symm.toLinearMap)
  let T : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  have hτdiff : ContDiff ℝ ∞ τ := T.contDiff.clm_apply contDiff_id
  have hτ : Continuous τ := hτdiff.continuous
  have hτval (a : G₁) : τ (b a.val.realElement) = (multiplier σ a.val : ℝ) := by
    have ha := (σR.mem_similitudes_iff a.val.val).mp a.val.prop
    change a.val.realElement * σR a.val.realElement =
      algebraMap ℝ B (multiplier σ a.val : ℝ) at ha
    change ℓ (b.symm (b a.val.realElement) * σR (b.symm (b a.val.realElement))) = _
    rw [b.symm_apply_apply, ha, Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  have hsq (a : G₁) : (multiplier σ a.val : ℝ) ^ 2 = 1 := by
    have ha : (multiplier σ a.val) ^ 2 = 1 := a.prop
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun r : ℝˣ => (r : ℝ)) ha
  have hc0 : coord (b y.val.realElement) = 1 := by
    change D.realMatrixEquiv C ((y.val⁻¹).realElement * b.symm (b y.val.realElement)) = 1
    rw [b.symm_apply_apply, ← AlgebraInvolution.Points.realElement_mul, inv_mul_cancel]
    exact map_one (D.realMatrixEquiv C)
  let Ω' := coord ⁻¹' Ω ∩ {z | 0 < (multiplier σ y.val : ℝ) * τ z}
  have hΩ' : IsOpen Ω' :=
    (hΩ.preimage coord.continuous).inter (isOpen_lt continuous_const (continuous_const.mul hτ))
  have h0 : coord (b y.val.realElement) ∈ Ω := by rw [hc0]; exact hΩ1
  refine ⟨Ω', Fm ∘ coord, hΩ', ⟨h0, ?_⟩, ?_, ?_⟩
  · change 0 < (multiplier σ y.val : ℝ) * τ (b y.val.realElement)
    rw [hτval, ← pow_two, hsq]
    exact zero_lt_one
  · exact hFm.comp coord.contDiff.contDiffOn (fun _ hz => hz.1)
  · intro a ha
    have hs : 0 < (multiplier σ y.val : ℝ) * (multiplier σ a.val : ℝ) := by
      have h := ha.2
      change 0 < (multiplier σ y.val : ℝ) * τ (b a.val.realElement) at h
      rwa [hτval] at h
    have hm : multiplier σ a.val = multiplier σ y.val := by
      apply Units.ext
      rcases sq_eq_one_iff.mp (hsq a) with h | h <;> rcases sq_eq_one_iff.mp (hsq y) with hy | hy <;>
        nlinarith
    let u : U := ⟨y⁻¹ * a, by
      change multiplier σ (y.val⁻¹ * a.val) = 1
      rw [map_mul, map_inv, hm, inv_mul_cancel]⟩
    have hprod : y * u.val = a := by
      change y * (y⁻¹ * a) = a
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hc : (e u).val.val = coord (b a.val.realElement) := by
      change D.realMatrixEquiv C (y.val⁻¹ * a.val).realElement =
        D.realMatrixEquiv C ((y.val⁻¹).realElement * b.symm (b a.val.realElement))
      rw [b.symm_apply_apply, AlgebraInvolution.Points.realElement_mul]
    have huΩ : (e u).val.val ∈ Ω := by rw [hc]; exact ha.1
    calc
      g (mk Λ (a, x)) = (f x y).val (mk (Δᵤ x y) (e u)) := hprod ▸ hf x y u
      _ = Fm ((e u).val.val) := hloc (e u) huΩ
      _ = (Fm ∘ coord) (b a.val.realElement) := congrArg Fm hc

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

/-- Restore the real scalar character and its finite scale twist on the adelic product. -/
def adelicFunctionOfQuotient (g : Q → ℂ) (a : D.AdelicPoints) : ℂ :=
  (inverseAdelicScaleCharacter σ χ a : ℂ) * g (mk Λ (D.normalizedAdelicProjection a))

omit [IsScalarTower E F A] in
theorem adelicFunctionOfQuotient_rational (g : Q → ℂ) (γ : AlgebraInvolution.similitudes σ)
    (a : D.AdelicPoints) :
    adelicFunctionOfQuotient D χ g (D.rationalDiagonal γ * a) =
      adelicFunctionOfQuotient D χ g a := by
  let r : Λ := ⟨rationalPoint σ γ, ⟨γ, rfl⟩⟩
  have hχ := inverseAdelicScaleCharacter_diagonal σ χ γ
  change inverseAdelicScaleCharacter σ χ (D.rationalDiagonal γ) = 1 at hχ
  have hr : D.normalizedAdelicProjection (D.rationalDiagonal γ) = r.val := rfl
  simp only [adelicFunctionOfQuotient, map_mul, hχ, one_mul, hr, mk_subgroup_mul]

omit [IsScalarTower E F A] in
theorem adelicFunctionOfQuotient_mul (g : Q → ℂ) (a b : D.AdelicPoints) :
    adelicFunctionOfQuotient D χ g (a * b) =
      (inverseAdelicScaleCharacter σ χ b : ℂ) *
        adelicFunctionOfQuotient D χ
          (g ∘ Langlands.QuotientIntegration.rightTranslate Λ (D.normalizedAdelicProjection b)) a := by
  have hr : Langlands.QuotientIntegration.rightTranslate Λ (D.normalizedAdelicProjection b)
      (mk Λ (D.normalizedAdelicProjection a)) =
      mk Λ (D.normalizedAdelicProjection a * D.normalizedAdelicProjection b) := rfl
  simp only [adelicFunctionOfQuotient, map_mul, Units.val_mul, Function.comp_apply, hr]
  ring

omit [IsScalarTower E F A] in
theorem adelicFunctionOfQuotient_scalar (g : Q → ℂ) (a : D.AdelicPoints)
    (r : positiveRealScalars) :
    adelicFunctionOfQuotient D χ g (a.1 * scalarPoint σ r.val, a.2) =
      (D.kottwitzPositiveScalarCharacter χ r : ℂ) * adelicFunctionOfQuotient D χ g a := by
  let b : D.AdelicPoints := (scalarPoint σ r.val, 1)
  have hχb : inverseAdelicScaleCharacter σ χ b = D.kottwitzPositiveScalarCharacter χ r := by
    change inverseAdelicScaleCharacter σ χ (scalarPoint σ r.val, 1) = _
    rw [inverseAdelicScaleCharacter_apply_real, scale_scalarPoint, D.kottwitzPositiveScalarCharacter_apply]
  have hnb : D.normalizedAdelicProjection b = (1 : QuotientPoints σ) := by
    have h := normalized_scalarPoint_mul_normOne σ r (1 : G₁)
    change normalized σ (scalarPoint σ r.val * 1) = 1 at h
    rw [mul_one] at h
    exact Prod.ext h rfl
  have hshift : g ∘ Langlands.QuotientIntegration.rightTranslate Λ
      (D.normalizedAdelicProjection b) = g := by
    rw [hnb]
    funext q
    obtain ⟨a, rfl⟩ := mk_surjective Λ q
    change g (mk Λ (a * 1)) = g (mk Λ a)
    rw [mul_one]
  have he := adelicFunctionOfQuotient_mul D χ g a b
  rw [hχb, hshift] at he
  have hab : a * b = (a.1 * scalarPoint σ r.val, a.2) := Prod.ext rfl (mul_one _)
  exact hab ▸ he

omit [IsScalarTower E F A] in
theorem adelicFunctionOfQuotient_finite_fixed (hJ : IsCompact (J : Set Gf))
    (g : Q → ℂ) (a : D.AdelicPoints) {k : Gf} (hk : k ∈ J)
    (hg : ∀ q, g (Langlands.QuotientIntegration.rightTranslate Λ ((1, k) : QuotientPoints σ) q) = g q) :
    adelicFunctionOfQuotient D χ g (a.1, a.2 * k) = adelicFunctionOfQuotient D χ g a := by
  let b : D.AdelicPoints := (1, k)
  have hχb : inverseAdelicScaleCharacter σ χ b = 1 := by
    rw [show b = (1, k) from rfl, inverseAdelicScaleCharacter_apply_finite]
    exact finiteScaleCharacter_eq_one_of_mem_compact σ χ J.toSubgroup hJ hk
  have hnb : D.normalizedAdelicProjection b = ((1, k) : QuotientPoints σ) :=
    Prod.ext (map_one (normalizedHom σ)) rfl
  have hshift : g ∘ Langlands.QuotientIntegration.rightTranslate Λ
      (D.normalizedAdelicProjection b) = g := by
    rw [hnb]
    exact funext hg
  have he := adelicFunctionOfQuotient_mul D χ g a b
  rw [hχb, hshift, Units.val_one, one_mul] at he
  have hab : a * b = (a.1, a.2 * k) := Prod.ext (mul_one _) rfl
  exact hab ▸ he

theorem adelicFunctionOfQuotient_smooth (hχ : Continuous χ)
    (g : Q → ℂ) (f : ∀ (x : Gf) (y : G₁), harrisUnitarySmoothQuotient n I C.distinguished (Δᵤ x y))
    (hf : ∀ (x : Gf) (y : G₁) (u : U),
      g (mk Λ (y * u.val, x)) = (f x y).val (mk (Δᵤ x y) (e u))) :
    adelicFunctionOfQuotient D χ g ∈ D.smoothFunctions := by
  obtain ⟨ℓ, hℓ⟩ := (Algebra.linearMap ℝ B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.injective_algebraMap_real)
  have hℓ1 : ℓ 1 = 1 := by
    have h := DFunLike.congr_fun hℓ 1
    change ℓ (algebraMap ℝ B 1) = 1 at h
    rwa [map_one] at h
  have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hχ' : Continuous fun r : ℝˣ => ((χ⁻¹) (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((hχ.comp hs).inv)
  rw [D.mem_smoothFunctions_iff]
  intro x
  have hsx := isSmoothOnNormOne_of_orbitRepresentatives D C J ℓ hℓ1 g f hf x
  have hext := isSmoothReal_extendFromNormOne σ ℓ hℓ1 χ⁻¹ hχ'
    (fun y => g (mk Λ (y, x))) hsx
  convert hext.const_smul (finiteScaleCharacter σ χ x : ℂ) using 1
  funext a
  simp only [adelicFunctionOfQuotient, inverseAdelicScaleCharacter_apply, Units.val_mul,
    extendFromNormOne, D.normalizedAdelicProjection_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.inv_apply]
  ring

end Langlands.Shimura.KottwitzGlobal
