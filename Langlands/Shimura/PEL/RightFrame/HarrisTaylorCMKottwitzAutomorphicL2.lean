import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicQuotient
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Fixed-character Harris automorphic forms in the compact quotient Hilbert space -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open NumberField MeasureTheory Filter
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

local notation "πf" => D.automorphicCharacterFiniteAction C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

theorem continuous_kottwitzAutomorphicQuotient (φ : Forms) :
    Continuous (D.kottwitzAutomorphicQuotient C χ φ) := by
  apply (leftQuotient_isOpenQuotientMap Λ).continuous_comp_iff.mp
  change Continuous fun x : H =>
    ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.val.val (x.1.val, x.2)
  obtain ⟨hSmooth, _, ⟨J, hFixed⟩, _, _⟩ := (D.mem_automorphicForms_iff C φ.val.val).mp φ.val.2
  apply continuous_iff_continuousAt.mpr
  intro x
  have hr : Continuous (fun t => φ.val.val (t, x.2)) :=
    continuous_of_isSmoothReal σ ((mem_smoothFunctions_iff φ.val.val).mp hSmooth x.2)
  have hfst : Continuous (fun y : H => y.1.val) := continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun y : H =>
      ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.val.val (y.1.val, x.2)) :=
    continuous_const.mul (hr.comp hfst)
  apply hc.continuousAt.congr
  have hopen : IsOpen {y : H | x.2⁻¹ * y.2 ∈ J.subgroup} :=
    J.openSubgroup.isOpen.preimage (continuous_const.mul continuous_snd)
  have hx : x ∈ {y : H | x.2⁻¹ * y.2 ∈ J.subgroup} := by
    change x.2⁻¹ * x.2 ∈ J.subgroup
    rw [inv_mul_cancel]
    exact J.subgroup.one_mem
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hyJ : x.2⁻¹ * y.2 ∈ J.subgroup := hy
  have hvalue := hFixed _ hyJ (y.1.val, x.2)
  rw [mul_inv_cancel_left] at hvalue
  have hchar : finiteScaleCharacter σ χ y.2 = finiteScaleCharacter σ χ x.2 := by
    calc
      _ = finiteScaleCharacter σ χ (x.2 * (x.2⁻¹ * y.2)) := by rw [mul_inv_cancel_left]
      _ = _ := by
        rw [map_mul, finiteScaleCharacter_eq_one_of_mem_compact σ χ J.subgroup J.isCompact hyJ,
          mul_one]
  rw [hvalue, hchar]

/-- The quotient functions obtained from fixed-character automorphic forms are continuous. -/
def kottwitzAutomorphicContinuousQuotient : Forms →ₗ[ℂ] C(Q, ℂ) where
  toFun φ := ⟨D.kottwitzAutomorphicQuotient C χ φ, D.continuous_kottwitzAutomorphicQuotient C χ φ⟩
  map_add' φ ψ := ContinuousMap.ext fun q =>
    congrFun ((D.kottwitzAutomorphicQuotient C χ).map_add φ ψ) q
  map_smul' c φ := ContinuousMap.ext fun q =>
    congrFun ((D.kottwitzAutomorphicQuotient C χ).map_smul c φ) q

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]

/-- The fixed-character automorphic forms in the \(L^2\) space of the compact quotient. -/
def kottwitzAutomorphicL2 : Forms →ₗ[ℂ] Lp ℂ 2 ν :=
  (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp (D.kottwitzAutomorphicContinuousQuotient C χ)

theorem kottwitzAutomorphicL2_coeFn (φ : Forms) :
    (D.kottwitzAutomorphicL2 C χ ν φ : Q → ℂ) =ᵐ[ν] D.kottwitzAutomorphicQuotient C χ φ :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) ν (D.kottwitzAutomorphicContinuousQuotient C χ φ)

theorem kottwitzAutomorphicL2_injective [ν.IsOpenPosMeasure] :
    Function.Injective (D.kottwitzAutomorphicL2 C χ ν) := by
  intro φ ψ h
  apply D.kottwitzAutomorphicQuotient_injective C χ
  have hc := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν h
  exact congrArg (fun f : C(Q, ℂ) => (f : Q → ℂ)) hc

variable (hν : ∀ z : QuotientPoints D.rationalInvolution,
  MeasurePreserving (rightTranslate (rationalSubgroup D.rationalInvolution) z) ν ν)

theorem kottwitzAutomorphicL2_finite_translate (g : Gf) (φ : Forms) :
    D.kottwitzAutomorphicL2 C χ ν (πf g φ) =
      (finiteScaleCharacter σ χ g : ℂ) •
        quotientRightRegular Λ ν hν ((1, g) : H) (D.kottwitzAutomorphicL2 C χ ν φ) := by
  let z : H := (1, g)
  let v := D.kottwitzAutomorphicL2 C χ ν φ
  let w := quotientRightRegular Λ ν hν z v
  let c : ℂ := finiteScaleCharacter σ χ g
  have hv := (hν z).quasiMeasurePreserving.ae_eq_comp (D.kottwitzAutomorphicL2_coeFn C χ ν φ)
  apply Lp.ext
  filter_upwards [D.kottwitzAutomorphicL2_coeFn C χ ν (πf g φ), hv,
    quotientRightRegular_coeFn Λ ν hν z v, Lp.coeFn_smul c w] with q hf hq hw hc
  change _ = (c • w) q
  rw [hf, D.kottwitzAutomorphicQuotient_finite_translate C χ g φ q, hc]
  change c * D.kottwitzAutomorphicQuotient C χ φ (rightTranslate Λ z q) = c * w q
  exact congrArg (c * ·) (hw.trans hq).symm

/-- At a compact finite level, being fixed is preserved and reflected by the Hilbert
space realization. -/
theorem kottwitzAutomorphicL2_fixed_iff [ν.IsOpenPosMeasure] (J : Subgroup Gf)
    (hJ : IsCompact (J : Set Gf)) (φ : Forms) :
    (∀ g ∈ J, πf g φ = φ) ↔
      ∀ g ∈ J, quotientRightRegular Λ ν hν ((1, g) : H) (D.kottwitzAutomorphicL2 C χ ν φ) =
        D.kottwitzAutomorphicL2 C χ ν φ := by
  have htranslate (g : Gf) (hg : g ∈ J) :
      D.kottwitzAutomorphicL2 C χ ν (πf g φ) =
        quotientRightRegular Λ ν hν ((1, g) : H) (D.kottwitzAutomorphicL2 C χ ν φ) := by
    simpa only [finiteScaleCharacter_eq_one_of_mem_compact σ χ J hJ hg, Units.val_one, one_smul]
      using D.kottwitzAutomorphicL2_finite_translate C χ ν hν g φ
  constructor
  · intro h g hg
    rw [← htranslate g hg, h g hg]
  · intro h g hg
    apply D.kottwitzAutomorphicL2_injective C χ ν
    rw [htranslate g hg, h g hg]

end Langlands.Shimura.CentralSimpleUnitaryData
