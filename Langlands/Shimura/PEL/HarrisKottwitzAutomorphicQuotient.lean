import Langlands.Global.AdelicCanonicalContinuousL2
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzFiniteScaleTwist
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneComparison
import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The automorphic forms of inverse central character on the canonical quotient -/

noncomputable section

open NumberField MeasureTheory Langlands.Global
open Langlands.Global.RestrictionSplitCentre
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzGlobal
open scoped CategoryTheory.MonObj TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Centre" => Subgroup.center (σ.Points ℝ)

/-- The inverse coefficient character restricted to the positive real scalar points. -/
def inversePositiveScaleCharacter (χ : Centre →* ℂˣ) : positiveRealScalars →* ℂˣ :=
  (adelicScaleCharacter σ χ⁻¹).comp
    ((MonoidHom.inl (σ.Points ℝ) σ.FiniteAdelicPoints).comp
      ((scalarPoint σ).comp positiveRealScalars.subtype))

theorem inversePositiveScaleCharacter_apply (χ : Centre →* ℂˣ) (r : positiveRealScalars) :
    inversePositiveScaleCharacter σ χ r = (χ (scalarCentral σ r.val))⁻¹ :=
  adelicScaleCharacter_scalar σ χ⁻¹ r

theorem continuous_adelicScaleCharacter [Module.Finite ℚ A] {χ : Centre →* ℂˣ}
    (hχ : Continuous χ) : Continuous (adelicScaleCharacter σ χ) := by
  have hscalar : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  exact hχ.comp (hscalar.comp (continuous_adelicScaleRatio σ))

theorem adelicScaleCharacter_normOne (χ : Centre →* ℂˣ) (g : normOne σ) :
    adelicScaleCharacter σ χ (g.val, 1) = 1 := by
  have hs : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  change χ (scalarCentral σ (scale σ g.val * (finiteScale σ 1).val⁻¹)) = 1
  rw [scale_normOne, map_one, OneMemClass.coe_one, inv_one, mul_one, hs, map_one]

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.GroupScheme

section Concrete

variable {E F : Type*} {A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "ε" => inversePositiveScaleCharacter σ χ
local notation "Forms" => D.automorphicCharacterForms C z ε
local notation "ξ" => adelicScaleCharacter σ χ

/-- Multiply a form of inverse positive central character by the adelic scale character. -/
def automorphicScaleTwist : Forms →ₗ[ℂ] (D.AdelicPoints → ℂ) where
  toFun φ p := (ξ p : ℂ) * φ.val.val p
  map_add' φ ψ := by
    funext p
    change (ξ p : ℂ) * (φ.val.val p + ψ.val.val p) =
      (ξ p : ℂ) * φ.val.val p + (ξ p : ℂ) * ψ.val.val p
    rw [mul_add]
  map_smul' c φ := by
    funext p
    change (ξ p : ℂ) * (c * φ.val.val p) = c * ((ξ p : ℂ) * φ.val.val p)
    rw [mul_left_comm]

theorem automorphicScaleTwist_injective : Function.Injective (D.automorphicScaleTwist C χ) := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact mul_left_cancel₀ (ξ p).ne_zero (congrFun h p)

theorem continuous_automorphicForm_of_smoothReal (φ : D.automorphicForms C) : Continuous φ.val := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨hs, -, ⟨K, hK⟩, -, -⟩ := (D.mem_automorphicForms_iff C φ.val).mp φ.property
  apply continuous_iff_continuousAt.mpr
  intro p
  have hs' : Continuous (fun q : D.AdelicPoints => φ.val (q.1, p.2)) :=
    (continuous_of_isSmoothReal σ (hs p.2)).comp continuous_fst
  apply hs'.continuousAt.congr
  have hcont : Continuous fun q : D.AdelicPoints => p.2⁻¹ * q.2 :=
    continuous_const.mul continuous_snd
  have hmem : p.2⁻¹ * p.2 ∈ K.subgroup := by simp
  filter_upwards [hcont.continuousAt.eventually_mem (K.openSubgroup.isOpen'.mem_nhds hmem)]
    with q hq
  simpa only [mul_inv_cancel_left] using (hK (p.2⁻¹ * q.2) hq (q.1, p.2)).symm

theorem continuous_automorphicScaleTwist (hχ : Continuous χ) (φ : Forms) :
    Continuous (D.automorphicScaleTwist C χ φ) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (Units.continuous_val.comp (continuous_adelicScaleCharacter σ hχ)).mul
    (D.continuous_automorphicForm_of_smoothReal C φ.val)

theorem automorphicScaleTwist_rational (φ : Forms) (a : (σ).similitudes) (p : D.AdelicPoints) :
    D.automorphicScaleTwist C χ φ (D.rationalDiagonal a * p) =
      D.automorphicScaleTwist C χ φ p := by
  obtain ⟨_, hφ, -, -, -⟩ :=
    (D.mem_automorphicForms_iff C φ.val.val).mp φ.val.property
  have ha : ξ (D.rationalDiagonal a) = 1 := adelicScaleCharacter_rational σ χ a
  change (ξ (D.rationalDiagonal a * p) : ℂ) * φ.val.val (D.rationalDiagonal a * p) =
    (ξ p : ℂ) * φ.val.val p
  rw [map_mul, ha, one_mul, hφ]

theorem automorphicScaleTwist_positiveScalar (φ : Forms) (r : positiveRealScalars)
    (p : D.AdelicPoints) :
    D.automorphicScaleTwist C χ φ ((scalarPoint σ r.val, 1) * p) =
      D.automorphicScaleTwist C χ φ p := by
  have hr : φ.val.val ((scalarPoint σ r.val, 1) * p) =
      (ε r : ℂ) * φ.val.val p := by
    have hComm := (Subgroup.mem_center_iff.mp (scalarCentral σ r.val).property) p.1
    change p.1 * scalarPoint σ r.val = scalarPoint σ r.val * p.1 at hComm
    have hp : (scalarPoint σ r.val, 1) * p = (p.1 * scalarPoint σ r.val, p.2) :=
      Prod.ext hComm.symm (one_mul p.2)
    rw [hp]
    exact D.automorphicPositiveRealScalar_apply C ε φ r p
  change (ξ ((scalarPoint σ r.val, 1) * p) : ℂ) * φ.val.val ((scalarPoint σ r.val, 1) * p) =
    (ξ p : ℂ) * φ.val.val p
  rw [map_mul, adelicScaleCharacter_scalar, hr, inversePositiveScaleCharacter_apply,
    Units.val_mul, mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem automorphicScaleTwist_finite (φ : Forms) (g : Gf) (p : D.AdelicPoints) :
    D.automorphicScaleTwist C χ φ (p * (1, g)) =
      (finiteScaleTwistCharacter σ χ g : ℂ) *
        D.automorphicScaleTwist C χ (D.automorphicCharacterFiniteAction C z ε g φ) p := by
  change (ξ (p * (1, g)) : ℂ) * φ.val.val (p * (1, g)) =
    (ξ (1, g) : ℂ) * ((ξ p : ℂ) *
      (D.automorphicFiniteAction C g φ.val).val p)
  have hp : p * (1, g) = (p.1, p.2 * g) := Prod.ext (mul_one p.1) rfl
  have hφ : (D.automorphicFiniteAction C g φ.val).val p = φ.val.val (p.1, p.2 * g) :=
    D.finiteTranslation_apply_coe g (D.automorphicToSmooth C φ.val) p
  rw [hφ, ← hp, map_mul, Units.val_mul]
  ac_rfl

theorem automorphicScaleTwist_compact (φ : Forms) (k : D.archimedeanCentralizer C)
    (hk : k.val ∈ normOne σ) (p : D.AdelicPoints) :
    D.automorphicScaleTwist C χ φ (p * (k.val, 1)) =
      D.automorphicScaleTwist C χ
        (D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C) k φ) p := by
  change (ξ (p * (k.val, 1)) : ℂ) * φ.val.val (p * (k.val, 1)) =
    (ξ p : ℂ) * (D.automorphicKAction C k φ.val).val p
  have hp : p * (k.val, 1) = (p.1 * k.val, p.2) := Prod.ext rfl (mul_one p.2)
  have hφ : (D.automorphicKAction C k φ.val).val p = φ.val.val (p.1 * k.val, p.2) :=
    D.realTranslation_apply_coe k.val (D.automorphicToSmooth C φ.val) p
  rw [hφ, ← hp, map_mul, adelicScaleCharacter_normOne σ χ ⟨k.val, hk⟩, mul_one]

end Concrete

section Canonical

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "B" => AdelicGroupPoints ℚ G
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "z" => D.positiveRealScalarStabilizer C
local notation "ε" => inversePositiveScaleCharacter σ χ
local notation "Forms" => D.automorphicCharacterForms C z ε

private theorem automorphicScaleTwist_leftInvariant (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (φ : Forms) (d : Γ) (x : B) :
    D.automorphicScaleTwist C χ φ (D.adelicPointsContinuousEquiv (d.val * x)) =
      D.automorphicScaleTwist C χ φ (D.adelicPointsContinuousEquiv x) := by
  let f := D.automorphicScaleTwist C χ φ ∘ D.adelicPointsContinuousEquiv
  let H : Subgroup B :=
    { carrier := {d | ∀ q, f (d * q) = f q}
      mul_mem' := fun {a b} ha hb q => by rw [mul_assoc, ha, hb]
      one_mem' := fun q => by rw [one_mul]
      inv_mem' := fun {a} ha q => by
        have h := ha (a⁻¹ * q)
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h
        exact h.symm }
  have hΓ : Γ ≤ H := by
    refine sup_le ?_ ?_
    · intro a ha q
      obtain ⟨r, hr⟩ := (D.mem_canonicalSubgroup_iff_scalar hD hG a).mp ha
      change D.automorphicScaleTwist C χ φ (D.adelicPointsContinuousEquiv (a * q)) = _
      rw [map_mul, hr]
      exact D.automorphicScaleTwist_positiveScalar C χ φ r _
    · rintro _ ⟨a, rfl⟩ q
      change D.automorphicScaleTwist C χ φ
        (D.adelicPointsContinuousEquiv (AdelicGroupPoints.rational ℚ G a * q)) = _
      rw [map_mul, D.adelicPointsContinuousEquiv_rational]
      exact D.automorphicScaleTwist_rational C χ φ _ _
  exact hΓ d.property x

/-- The scale twist descends to a continuous function on the canonical adelic quotient. -/
def automorphicScaleTwistToCanonical (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (hχ : Continuous χ) : Forms →ₗ[ℂ] C(CanonicalQuotient ℚ G, ℂ) where
  toFun φ :=
    let f := D.automorphicScaleTwist C χ φ ∘ D.adelicPointsContinuousEquiv
    let h := D.automorphicScaleTwist_leftInvariant C χ hD hG φ
    ⟨LeftCosetSpace.lift Γ f h, LeftCosetSpace.continuous_lift Γ f h
      ((D.continuous_automorphicScaleTwist C χ hχ φ).comp
        D.adelicPointsContinuousEquiv.continuous)⟩
  map_add' φ ψ := by
    apply ContinuousMap.ext
    intro q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    exact congrFun (map_add (D.automorphicScaleTwist C χ) φ ψ) _
  map_smul' c φ := by
    apply ContinuousMap.ext
    intro q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    exact congrFun (map_smul (D.automorphicScaleTwist C χ) c φ) _

@[simp] theorem automorphicScaleTwistToCanonical_mk (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ) (φ : Forms) (x : B) :
    D.automorphicScaleTwistToCanonical C χ hD hG hχ φ (LeftCosetSpace.mk Γ x) =
      D.automorphicScaleTwist C χ φ (D.adelicPointsContinuousEquiv x) :=
  rfl

theorem automorphicScaleTwistToCanonical_injective (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ) :
    Function.Injective (D.automorphicScaleTwistToCanonical C χ hD hG hχ) := by
  intro φ ψ h
  apply D.automorphicScaleTwist_injective C χ
  funext p
  have hp := congrArg (fun f : C(CanonicalQuotient ℚ G, ℂ) =>
    f (LeftCosetSpace.mk Γ (D.adelicPointsContinuousEquiv.symm p))) h
  simpa only [automorphicScaleTwistToCanonical_mk, ContinuousMulEquiv.apply_symm_apply] using hp

theorem automorphicScaleTwistToCanonical_finite (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (g : FiniteAdelicGroupPoints ℚ G) (φ : Forms) :
    (D.automorphicScaleTwistToCanonical C χ hD hG hχ φ).comp
        (LeftCosetSpace.rightTranslateHomeomorph Γ (AdelicGroupPoints.ofFinite ℚ G g)) =
      (finiteScaleTwistCharacter σ χ (D.finiteAdelicPointsContinuousEquiv g) : ℂ) •
        D.automorphicScaleTwistToCanonical C χ hD hG hχ
          (D.automorphicCharacterFiniteAction C z ε (D.finiteAdelicPointsContinuousEquiv g) φ) := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  change D.automorphicScaleTwistToCanonical C χ hD hG hχ φ
    (LeftCosetSpace.rightTranslate Γ (AdelicGroupPoints.ofFinite ℚ G g) (LeftCosetSpace.mk Γ x)) = _
  rw [LeftCosetSpace.rightTranslate_mk, automorphicScaleTwistToCanonical_mk,
    map_mul, D.adelicPointsContinuousEquiv_ofFinite, D.automorphicScaleTwist_finite]
  rfl

theorem automorphicScaleTwistToCanonical_compact (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (k : D.archimedeanCentralizer C) (hk : k.val ∈ normOne σ) (φ : Forms) :
    (D.automorphicScaleTwistToCanonical C χ hD hG hχ φ).comp
        (LeftCosetSpace.rightTranslateHomeomorph Γ
          (AdelicGroupPoints.ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm k.val))) =
      D.automorphicScaleTwistToCanonical C χ hD hG hχ
        (D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C) k φ) := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  change D.automorphicScaleTwistToCanonical C χ hD hG hχ φ
    (LeftCosetSpace.rightTranslate Γ
      (AdelicGroupPoints.ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm k.val))
      (LeftCosetSpace.mk Γ x)) = _
  rw [LeftCosetSpace.rightTranslate_mk, automorphicScaleTwistToCanonical_mk,
    map_mul, D.adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply,
    D.automorphicScaleTwist_compact C χ φ k hk]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Along infinitesimal multiplier-zero directions, the derivative of the descended form
is the descended Lie action evaluated at the same quotient point. -/
theorem hasDerivAt_automorphicScaleTwistToCanonical_normOne (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (X : (((σ).baseChange ℝ).lieMultiplierHom D.injective_algebraMap_real).ker)
    (φ : Forms) (q : CanonicalQuotient ℚ G) :
    HasDerivAt (fun t : ℝ => D.automorphicScaleTwistToCanonical C χ hD hG hχ φ
      (LeftCosetSpace.rightTranslate Γ (AdelicGroupPoints.ofInfinite ℚ G
        (D.infiniteAdelicPointsContinuousEquiv.symm (normOnePointsExp D C (t • X)).val)) q))
      (D.automorphicScaleTwistToCanonical C χ hD hG hχ
        (D.automorphicCharacterLieAction C z ε (D.positiveRealScalarStabilizer_ad C)
          ((1 : ℂ) ⊗ₜ[ℝ] X.val) φ) q) 0 := by
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  let a := D.adelicPointsContinuousEquiv x
  let c : ℂ := adelicScaleCharacter σ χ a
  have hcurve (t : ℝ) :
      D.automorphicScaleTwistToCanonical C χ hD hG hχ φ
        (LeftCosetSpace.rightTranslate Γ (AdelicGroupPoints.ofInfinite ℚ G
          (D.infiniteAdelicPointsContinuousEquiv.symm (normOnePointsExp D C (t • X)).val))
          (LeftCosetSpace.mk Γ x)) =
        c * φ.val.val (a.1 * D.pointsExp C (t • X.val), a.2) := by
    rw [LeftCosetSpace.rightTranslate_mk, automorphicScaleTwistToCanonical_mk, map_mul,
      D.adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
    let b := normOnePointsExp D C (t • X)
    change (adelicScaleCharacter σ χ (a * (b.val, 1)) : ℂ) *
      φ.val.val (a.1 * b.val, a.2 * 1) = _
    rw [map_mul, adelicScaleCharacter_normOne σ χ b, mul_one, mul_one]
    rfl
  simp_rw [hcurve]
  exact (D.hasDerivAt_automorphicPointsExp C φ.val a X.val).const_mul c

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

/-- On a compact canonical quotient the twisted forms have canonical Hilbert classes. -/
def automorphicScaleTwistToL2 (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (hχ : Continuous χ) : Forms →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ G) :=
  (canonicalContinuousToL2 hG).toLinearMap.comp (D.automorphicScaleTwistToCanonical C χ hD hG hχ)

theorem automorphicScaleTwistToL2_injective (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ) :
    Function.Injective (D.automorphicScaleTwistToL2 C χ hD hG hχ) :=
  (canonicalContinuousToL2_injective hG).comp
    (D.automorphicScaleTwistToCanonical_injective C χ hD hG hχ)

theorem automorphicScaleTwistToL2_finite (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (g : FiniteAdelicGroupPoints ℚ G) (φ : Forms) :
    canonicalL2RightAction ℚ G centralSplitTorusCharacter hG (AdelicGroupPoints.ofFinite ℚ G g)
        (D.automorphicScaleTwistToL2 C χ hD hG hχ φ) =
      (finiteScaleTwistCharacter σ χ (D.finiteAdelicPointsContinuousEquiv g) : ℂ) •
        D.automorphicScaleTwistToL2 C χ hD hG hχ
          (D.automorphicCharacterFiniteAction C z ε (D.finiteAdelicPointsContinuousEquiv g) φ) := by
  change canonicalL2RightAction ℚ G centralSplitTorusCharacter hG _
      (canonicalContinuousToL2 hG (D.automorphicScaleTwistToCanonical C χ hD hG hχ φ)) =
    _ • canonicalContinuousToL2 hG _
  rw [← canonicalContinuousToL2_rightTranslate, D.automorphicScaleTwistToCanonical_finite C χ,
    map_smul]

theorem automorphicScaleTwistToL2_compact (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (k : D.archimedeanCentralizer C) (hk : k.val ∈ normOne σ) (φ : Forms) :
    canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
        (AdelicGroupPoints.ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm k.val))
        (D.automorphicScaleTwistToL2 C χ hD hG hχ φ) =
      D.automorphicScaleTwistToL2 C χ hD hG hχ
        (D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C) k φ) := by
  change canonicalL2RightAction ℚ G centralSplitTorusCharacter hG _
      (canonicalContinuousToL2 hG (D.automorphicScaleTwistToCanonical C χ hD hG hχ φ)) =
    canonicalContinuousToL2 hG _
  rw [← canonicalContinuousToL2_rightTranslate,
    D.automorphicScaleTwistToCanonical_compact C χ hD hG hχ k hk]

set_option maxHeartbeats 1800000 in
/-- The scale twist carries automorphic forms into the compact-finite, finite-level part of
the canonical Hilbert space. -/
theorem automorphicScaleTwistToL2_mem_finite (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (K : Subgroup B)
    (hK : K.comap (AdelicGroupPoints.ofInfinite ℚ G).toMonoidHom =
      D.infiniteArchimedeanCompact C) (φ : Forms) :
    D.automorphicScaleTwistToL2 C χ hD hG hχ φ ∈ canonicalL2FiniteSubmodule hG K := by
  let : Module.Finite ℚ A := D.finite_rat
  let ψ := D.automorphicToSmooth C φ.val
  obtain ⟨_, ⟨L, hL⟩, hfinite, _⟩ :=
    (D.mem_smoothAutomorphicForms_iff C ψ).mp (D.automorphicToSmooth_mem C φ.val)
  apply (mem_canonicalL2FiniteSubmodule hG K _).2
  constructor
  · let : AddCommGroup Forms := Submodule.addCommGroup (D.automorphicCharacterForms C z ε)
    let : Module ℂ Forms := Submodule.module (D.automorphicCharacterForms C z ε)
    let ρ := D.automorphicCharacterKAction C z ε (D.positiveRealScalarStabilizer_commute C)
    let U : Forms →ₗ[ℂ] D.smoothFunctions :=
      (D.automorphicToSmooth C).comp (D.automorphicCharacterForms C z ε).subtype
    have hU : Function.Injective U :=
      (D.automorphicToSmooth_injective C).comp Subtype.val_injective
    let S := Langlands.FiniteVectors.orbitSpan (D.archimedeanTranslation C) ψ
    have : FiniteDimensional ℂ S := hfinite
    have hker : LinearMap.ker U = ⊥ := LinearMap.ker_eq_bot.mpr hU
    have : FiniteDimensional ℂ (LinearMap.ker U) := by
      rw [hker]
      infer_instance
    have : FiniteDimensional ℂ (S.comap U) := inferInstance
    let T := D.automorphicScaleTwistToL2 C χ hD hG hχ
    apply Submodule.finiteDimensional_of_le (S₂ := (S.comap U).map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    have hg : D.infiniteAdelicPointsContinuousEquiv g.val ∈ D.archimedeanCompact C :=
      Eq.mp (congrArg (fun L : Subgroup _ => g.val ∈ L) hK) g.property
    let k : D.archimedeanCentralizer C := ⟨D.infiniteAdelicPointsContinuousEquiv g.val, hg.1⟩
    have hk : k.val ∈ normOne σ := by
      have hm : multiplier σ k.val = 1 := hg.2
      change multiplier σ k.val ^ 2 = 1
      rw [hm, one_pow]
    have he : D.infiniteAdelicPointsContinuousEquiv.symm k.val = g.val :=
      D.infiniteAdelicPointsContinuousEquiv.symm_apply_apply g.val
    change canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
      (AdelicGroupPoints.ofInfinite ℚ G g.val)
      (D.automorphicScaleTwistToL2 C χ hD hG hχ φ) ∈ (S.comap U).map T
    rw [← he, D.automorphicScaleTwistToL2_compact C χ hD hG hχ k hk φ]
    refine Submodule.mem_map_of_mem (p := S.comap U) (f := T) ?_
    show U (ρ k φ) ∈ S
    have hUk : U (ρ k φ) = D.archimedeanTranslation C k ψ := rfl
    rw [hUk]
    exact Langlands.FiniteVectors.action_mem_orbitSpan (D.archimedeanTranslation C) k ψ
  · let e := D.finiteAdelicPointsContinuousEquiv
    refine ⟨L.subgroup.comap e.toMonoidHom, L.openSubgroup.isOpen.preimage e.continuous, ?_⟩
    intro g hg
    have hg' : e g ∈ L.subgroup := hg
    have hχg : finiteScaleTwistCharacter σ χ (e g) = 1 :=
      le_finiteScaleTwistCharacter_ker_of_compact σ χ L.isCompact hg'
    have hfix : D.automorphicCharacterFiniteAction C z ε (e g) φ = φ := by
      apply Subtype.ext
      apply Subtype.ext
      funext p
      change (D.finiteTranslation (e g) ψ : D.AdelicPoints → ℂ) p = (ψ : D.AdelicPoints → ℂ) p
      rw [D.finiteTranslation_apply_coe]
      exact hL _ hg' p
    rw [D.automorphicScaleTwistToL2_finite C χ hD hG hχ, hχg, Units.val_one, one_smul, hfix]

set_option maxRecDepth 4096 in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The multiplier-zero derivative is represented by the corresponding twisted Lie action
in the norm of the canonical Hilbert space. -/
theorem hasDerivAt_automorphicScaleTwistToL2_normOne (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (hχ : Continuous χ)
    (X : (((σ).baseChange ℝ).lieMultiplierHom D.injective_algebraMap_real).ker)
    (φ : Forms) :
    HasDerivAt (fun t : ℝ => canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
      (AdelicGroupPoints.ofInfinite ℚ G
        (D.infiniteAdelicPointsContinuousEquiv.symm (normOnePointsExp D C (t • X)).val))
      (D.automorphicScaleTwistToL2 C χ hD hG hχ φ))
      (D.automorphicScaleTwistToL2 C χ hD hG hχ
        (D.automorphicCharacterLieAction C z ε (D.positiveRealScalarStabilizer_ad C)
          ((1 : ℂ) ⊗ₜ[ℝ] X.val) φ)) 0 := by
  let g (t : ℝ) : B := AdelicGroupPoints.ofInfinite ℚ G
    (D.infiniteAdelicPointsContinuousEquiv.symm (D.pointsExp C (t • X.val)))
  have hg : Continuous g := (AdelicGroupPoints.ofInfinite ℚ G).continuous.comp
    (D.infiniteAdelicPointsContinuousEquiv.symm.continuous.comp
      (continuous_pointsExp_smul D C X.val))
  have hg0 : g 0 = 1 := by
    simp only [g, zero_smul, D.pointsExp_zero C, map_one]
  have hgadd (s t : ℝ) : g (s + t) = g s * g t := by
    simp only [g, pointsExp_smul_add D C, map_mul]
  let T := D.automorphicScaleTwistToCanonical C χ hD hG hχ
  let ψ := D.automorphicCharacterLieAction C z ε (D.positiveRealScalarStabilizer_ad C)
    ((1 : ℂ) ⊗ₜ[ℝ] X.val) φ
  let U (t : ℝ) : C(CanonicalQuotient ℚ G, ℂ) :=
    (T φ).comp (LeftCosetSpace.rightTranslateHomeomorph Γ (g t))
  let V (t : ℝ) : C(CanonicalQuotient ℚ G, ℂ) :=
    (T ψ).comp (LeftCosetSpace.rightTranslateHomeomorph Γ (g t))
  have hV : Continuous V := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (T ψ).continuous.comp ((MulOpposite.continuous_op.comp
      (hg.comp continuous_fst)).smul continuous_snd)
  have hpoint (q : CanonicalQuotient ℚ G) (t : ℝ) :
      HasDerivAt (fun s : ℝ => U s q) (V t q) t := by
    let b := LeftCosetSpace.rightTranslate Γ (g t) q
    have hzero : HasDerivAt (fun s : ℝ => U s b) (T ψ b) 0 :=
      D.hasDerivAt_automorphicScaleTwistToCanonical_normOne C χ hD hG hχ X φ b
    have hs := hzero.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    simp only [one_smul, id_eq] at hs
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change (T φ) (LeftCosetSpace.rightTranslate Γ (g s) q) =
      (T φ) (LeftCosetSpace.rightTranslate Γ (g (s - t))
        (LeftCosetSpace.rightTranslate Γ (g t) q))
    have hst : t + (s - t) = s := by abel
    rw [LeftCosetSpace.rightTranslate_mul, ← hgadd, hst]
  have hU (t : ℝ) : (∫ s in 0..t, V s) + U 0 = U t := by
    apply ContinuousMap.ext
    intro q
    change ContinuousMap.evalCLM ℂ q (∫ s in 0..t, V s) + U 0 q = U t q
    rw [← (ContinuousMap.evalCLM ℂ q).intervalIntegral_comp_comm (hV.intervalIntegrable _ _)]
    change (∫ s in 0..t, V s q) + U 0 q = U t q
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hpoint q s)
      ((ContinuousMap.evalCLM ℂ q).continuous.comp hV |>.intervalIntegrable _ _),
      sub_add_cancel]
  have hd : HasDerivAt U (V 0) 0 := by
    refine ((intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable 0 0)
      hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).add_const
        (U 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hU t).symm)
  let L := (canonicalContinuousToL2 hG).restrictScalars ℝ
  have hL : HasDerivAt (fun t => L (U t)) (L (V 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hd
  have hV0 : V 0 = T ψ := by
    apply ContinuousMap.ext
    intro q
    change T ψ (LeftCosetSpace.rightTranslate Γ (g 0) q) = T ψ q
    rw [hg0, LeftCosetSpace.rightTranslate_one]
  rw [hV0] at hL
  exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    (canonicalContinuousToL2_rightTranslate hG (g t) (T φ)).symm)

end Canonical

end Langlands.Shimura.CentralSimpleUnitaryData
