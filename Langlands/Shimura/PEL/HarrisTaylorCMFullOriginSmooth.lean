import Langlands.Shimura.PEL.HarrisTaylorCMFullSectionFrames
import Langlands.Shimura.Unitary.HarrisUnitaryFormCochain
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smoothness of origin evaluation on the real Harris similitude group -/

noncomputable section

open NumberField _root_.Algebra TopologicalSpace Set
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G⁺" => harrisPositiveSubgroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "σ∞" => harrisArchimedeanInvolution (r + 1) I d
local notation "ν" => (σ∞).multiplier
local notation "j" => (σ∞).unitaryInclusion
local notation "z∞" => harrisSplitCentralScalar (r + 1) I d
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U ρF)
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "B" => ℝ ⊗[ℚ] A
local notation "v" => harrisUnitaryMatrix (n := r + 1) («I» := I) («d» := d)

local instance cmHarrisFullOriginFintypeEmb : Fintype I := Fintype.ofFinite I

attribute [local instance high] harrisMatrixTupleNormTopology

private def harrisMultiplierEntry : M →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp
    ((Matrix.entryLinearMap ℝ ℂ (0 : Fin (r + 1)) (0 : Fin (r + 1))).comp (LinearMap.proj d))

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
private theorem harrisMultiplierEntry_one : harrisMultiplierEntry D C 1 = 1 := by
  change ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) 0 0).re = 1
  rw [Matrix.one_apply_eq, Complex.one_re]

/-- The multiplier recovered from the real part of an entry of `x σ∞(x)`. -/
def cmHarrisFullMatrixMultiplier (x : M) : ℝ := harrisMultiplierEntry D C (x * σ∞ x)

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
/-- The ambient formula agrees with the multiplier at a real similitude. -/
theorem cmHarrisFullMatrixMultiplier_apply (t : Gℝ) :
    cmHarrisFullMatrixMultiplier D C t.val.1.val = (ν t : ℝ) := by
  have ht := ((σ∞).mem_similitudes_iff t.val).mp t.2
  change t.val.1.val * σ∞ t.val.1.val = algebraMap ℝ M (ν t : ℝ) at ht
  rw [cmHarrisFullMatrixMultiplier, ht, Algebra.algebraMap_eq_smul_one, map_smul,
    harrisMultiplierEntry_one, smul_eq_mul, mul_one]

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
theorem contDiff_cmHarrisFullMatrixMultiplier :
    ContDiff ℝ ∞ (cmHarrisFullMatrixMultiplier D C) :=
  (harrisMultiplierEntry D C).toContinuousLinearMap.contDiff.comp
    (contDiff_id.mul (σ∞).linear.toContinuousLinearMap.contDiff)

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
private theorem normOneMatrix_eq (b : G⁺) :
    v (harrisPositiveUnitaryProjection b) =
      (Real.sqrt (cmHarrisFullMatrixMultiplier D C b.val.val.1.val))⁻¹ • b.val.val.1.val := by
  let h := harrisPositiveUnitaryProjection b
  obtain ⟨a, ha⟩ := harrisPositiveUnitaryProjection_factor b
  change b.val = z∞ a.val * j h at ha
  have hμ : (ν b.val : ℝ) = (a.val : ℝ) ^ 2 := by
    rw [ha, map_mul, show ν (j h) = 1 from rfl, mul_one,
      harrisSplitCentralScalar_multiplier, Units.val_pow_eq_pow_val]
  rw [cmHarrisFullMatrixMultiplier_apply, hμ, Real.sqrt_sq a.2.le, ha]
  change v h = (a.val : ℝ)⁻¹ • (algebraMap ℝ M (a.val : ℝ) * v h)
  rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ a.val.ne_zero, one_smul]

/-- Evaluate a global form on the tangent frame at the ball origin. -/
def cmHarrisFullOriginValue {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) (Y : Fin q → M) : Vc :=
  cmHarrisFullSectionAt D C U ρ s t g (harrisBallOrigin r)
    (fun i => harrisBallFrame (1 : G¹) (Y i))

omit [IsCMField F] in
/-- In real algebra coordinates, origin evaluation has a smooth local extension. -/
theorem cmHarrisFullOriginValue_local {q m : ℕ} (s : (Ω).X q) (g : Gf) (Y : Fin q → M)
    (c : B ≃ₗ[ℝ] (Fin m → ℝ)) (x₀ : D.rationalInvolution.Points ℝ) :
    ∃ (O : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → Vc),
      IsOpen O ∧ c x₀.realElement ∈ O ∧ ContDiffOn ℝ ∞ f O ∧
      ∀ x : D.rationalInvolution.Points ℝ, c x.realElement ∈ O →
        cmHarrisFullOriginValue D C U ρ s (chart x) g Y = f (c x.realElement) := by
  let t₀ := chart x₀
  let P : (Fin m → ℝ) →ₗ[ℝ] M :=
    (LinearMap.mul ℝ M (t₀⁻¹).val.1.val).comp ((D.realMatrixEquiv C).toLinearMap.comp c.symm.toLinearMap)
  have hP (x : D.rationalInvolution.Points ℝ) : P (c x.realElement) = (t₀⁻¹ * chart x).val.1.val := by
    change (t₀⁻¹).val.1.val * (D.realMatrixEquiv C) (c.symm (c x.realElement)) = _
    rw [c.symm_apply_apply]
    rfl
  let μ : (Fin m → ℝ) → ℝ := cmHarrisFullMatrixMultiplier D C ∘ P
  have hμ : ContDiff ℝ ∞ μ :=
    (contDiff_cmHarrisFullMatrixMultiplier D C).comp P.toContinuousLinearMap.contDiff
  let O₁ := {y | 0 < μ y}
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const hμ.continuous
  let N (y : Fin m → ℝ) : M := (Real.sqrt (μ y))⁻¹ • P y
  have hN : ContDiffOn ℝ ∞ N O₁ :=
    ((hμ.contDiffOn.sqrt fun _ hy => ne_of_gt hy).inv
      (fun _ hy => (Real.sqrt_pos.mpr hy).ne')).smul P.toContinuousLinearMap.contDiff.contDiffOn
  have hNval (x : D.rationalInvolution.Points ℝ) (hx : c x.realElement ∈ O₁) :
      ∃ b : G⁺, chart x = t₀ * b.val ∧ N (c x.realElement) = v (harrisPositiveUnitaryProjection b) := by
    have hb : t₀⁻¹ * chart x ∈ G⁺ := by
      change 0 < (ν (t₀⁻¹ * chart x) : ℝ)
      change 0 < cmHarrisFullMatrixMultiplier D C (P (c x.realElement)) at hx
      rwa [hP, cmHarrisFullMatrixMultiplier_apply] at hx
    let b : G⁺ := ⟨t₀⁻¹ * chart x, hb⟩
    refine ⟨b, (mul_inv_cancel_left _ _).symm, ?_⟩
    rw [normOneMatrix_eq]
    change (Real.sqrt (cmHarrisFullMatrixMultiplier D C (P (c x.realElement))))⁻¹ •
      P (c x.realElement) = _
    rw [hP]
  let O := O₁ ∩ N ⁻¹' harrisOrbitBallDomain r I d
  let α := cmHarrisFullSectionSlice D C U ρ s t₀ g
  let f (y : Fin m → ℝ) := harrisFramePullback d α (N y) Y
  have hx₀ : c x₀.realElement ∈ O₁ := by
    change 0 < cmHarrisFullMatrixMultiplier D C (P (c x₀.realElement))
    rw [hP, show chart x₀ = t₀ from rfl, inv_mul_cancel, cmHarrisFullMatrixMultiplier_apply,
      map_one, Units.val_one]
    exact zero_lt_one
  obtain ⟨b₀, _, hb₀⟩ := hNval x₀ hx₀
  refine ⟨O, f, hN.continuousOn.isOpen_inter_preimage hO₁ isOpen_harrisOrbitBallDomain,
    ⟨hx₀, show N (c x₀.realElement) ∈ harrisOrbitBallDomain r I d from
      hb₀.symm ▸ harrisUnitaryMatrix_mem_harrisOrbitBallDomain (harrisPositiveUnitaryProjection b₀)⟩,
    ?_, ?_⟩
  · have hf := (contDiffOn_harrisFramePullback
      (contDiffOn_cmHarrisFullSectionSlice D C U ρ s t₀ g)).comp
        (hN.mono inter_subset_left) (fun _ (hy : _ ∈ O) => hy.2)
    exact (ContinuousAlternatingMap.apply ℝ M Vc Y).contDiff.comp_contDiffOn hf
  · intro x hx
    obtain ⟨b, hb, hN'⟩ := hNval x hx.1
    change cmHarrisFullOriginValue D C U ρ s (chart x) g Y = harrisFramePullback d α (N (c x.realElement)) Y
    dsimp only [α]
    rw [hb, hN', harrisFramePullback_harrisUnitaryMatrix_apply, cmHarrisFullOriginValue,
      cmHarrisFullSectionAt_frame, cmHarrisFullSectionSlice_apply]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
