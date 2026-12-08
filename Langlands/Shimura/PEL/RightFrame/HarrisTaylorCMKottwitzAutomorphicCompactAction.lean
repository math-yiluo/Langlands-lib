import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicL2
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule

/-! # The real stabilizer action on the Harris automorphic quotient -/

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

local notation "G₁" => normOne σ
local notation "K∞" => D.archimedeanCentralizer C
local notation "κ" => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C)
  (D.kottwitzPositiveScalarCharacter χ) (D.positiveRealScalarStabilizer_commute C)

/-- The descended quotient functions transform by normalized real translation,
with the inverse character on the positive scalar part. -/
theorem kottwitzAutomorphicQuotient_compact_translate (k : K∞) (φ : Forms) (q : Q) :
    D.kottwitzAutomorphicQuotient C χ (κ k φ) q =
      ((χ (scalarCentral σ (scale σ k.val)))⁻¹ : ℂˣ).val *
        D.kottwitzAutomorphicQuotient C χ φ (rightTranslate Λ ((normalized σ k.val, 1) : H) q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    let z : H := (normalized σ k.val, 1)
    let xk : H := (x.1 * normalized σ k.val, x.2)
    have hp : x * z = xk := Prod.ext rfl (mul_one _)
    rw [rightTranslate_mk Λ z x, hp, D.kottwitzAutomorphicQuotient_mk C χ _ x,
      D.kottwitzAutomorphicQuotient_mk C χ φ xk]
    have hn0 := normalized_scalarPoint_mul_normOne σ 1 x.1
    change normalized σ (scalarPoint σ 1 * x.1.val) = x.1 at hn0
    rw [map_one, one_mul] at hn0
    have hn : normalized σ (x.1.val * k.val) = xk.1 :=
      (map_mul (normalizedHom σ) _ _).trans (congrArg (· * normalized σ k.val) hn0)
    have hs : scale σ (x.1.val * k.val) = scale σ k.val := by
      rw [scale_mul, scale_normOne, one_mul]
    have hf := D.automorphicCharacterNormOneRestriction_reconstruct C
      (D.kottwitzPositiveScalarCharacter χ) φ (x.1.val * k.val) x.2
    rw [D.kottwitzPositiveScalarCharacter_apply χ] at hf
    change φ.val.val (x.1.val * k.val, x.2) =
      ((χ (scalarCentral σ (scale σ (x.1.val * k.val))))⁻¹ : ℂˣ).val *
        φ.val.val ((normalized σ (x.1.val * k.val)).val, x.2) at hf
    rw [hs, hn] at hf
    change _ * (D.automorphicKAction C k φ.val).val (x.1.val, x.2) = _
    rw [D.automorphicKAction_apply_coe C k φ.val, hf]
    exact mul_left_comm _ _ _

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]
  (hν : ∀ z : QuotientPoints D.rationalInvolution,
    MeasurePreserving (rightTranslate (rationalSubgroup D.rationalInvolution) z) ν ν)

local notation "π" => quotientRightRegular Λ ν hν
local notation "L2" => Lp ℂ 2 ν

/-- The action of the full real stabilizer on the quotient Hilbert space, with
the inverse central character on the positive scalar part. -/
def kottwitzQuotientCompactRepresentation : Representation ℂ K∞ L2 :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    ((extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf))).comp
      (D.archimedeanCentralizer C).subtype)

/-- The map sending fixed-character automorphic forms to their classes in
`L²(ν)` intertwines the real stabilizer action for a finite
right-translation-invariant measure on the compact quotient. -/
def kottwitzAutomorphicL2CompactIntertwiner :
    (κ).IntertwiningMap (D.kottwitzQuotientCompactRepresentation C χ ν hν) where
  toLinearMap := D.kottwitzAutomorphicL2 C χ ν
  isIntertwining' := fun k => by
    apply LinearMap.ext
    intro φ
    let z : H := (normalized σ k.val, 1)
    let v := D.kottwitzAutomorphicL2 C χ ν φ
    let w := π z v
    let c : ℂ := ((χ (scalarCentral σ (scale σ k.val)))⁻¹ : ℂˣ).val
    change D.kottwitzAutomorphicL2 C χ ν (κ k φ) = c • w
    have hv := (hν z).quasiMeasurePreserving.ae_eq_comp (D.kottwitzAutomorphicL2_coeFn C χ ν φ)
    apply Lp.ext
    filter_upwards [D.kottwitzAutomorphicL2_coeFn C χ ν (κ k φ), hv,
      quotientRightRegular_coeFn Λ ν hν z v, Lp.coeFn_smul c w] with q hf hq hw hc
    rw [hf, D.kottwitzAutomorphicQuotient_compact_translate C χ k φ q, hc]
    change c * D.kottwitzAutomorphicQuotient C χ φ (rightTranslate Λ z q) = c * w q
    exact congrArg (c * ·) (hw.trans hq).symm

end Langlands.Shimura.CentralSimpleUnitaryData
