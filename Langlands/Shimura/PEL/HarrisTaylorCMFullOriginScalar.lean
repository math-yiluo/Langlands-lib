import Langlands.Shimura.PEL.HarrisTaylorCMFullOriginSlice
import Langlands.Shimura.PEL.HarrisTaylorCMFullCochainDescent
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative

/-! # The split scalar on origin cochain values -/

noncomputable section

open NumberField _root_.Algebra Filter
open scoped Classical TensorProduct ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution Langlands.Analysis Langlands.Archimedean
  Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.Coefficients
  Langlands.Shimura.KottwitzReal LevelHecke CompactOpenLevel CentralSimpleUnitaryData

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

local notation "n" => r + 1
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "RF" => harrisUnitaryLieRealForm n I d
local notation "z∞" => harrisSplitCentralScalar n I d
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "ρT" => cmHarrisFullTensorCompactAction D C U ρ
local notation "πT" => cmHarrisFullTensorLieAction D C U ρ
local notation "ρℝ" => cmHarrisRealCoefficientRep D C ρ
local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "Eval" => cmHarrisFullTwistedTensorEval D U C ρ
local notation "c" => cmHarrisFullOriginAlternating D C U ρ
local notation "o" => harrisBallOrigin r
local notation "V" => (Fin r → ℂ)
local notation "Vc" => (CoefficientIndex K W → ℂ)

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup S := Submodule.addCommGroup _

private local instance : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) («M» := S) (N := Wℂ)

private local instance : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

omit [IsCMField F] [Module.Finite ℚ A] in
/-- The chart maps positive scalars in the actual stabilizer to matrix scalars. -/
theorem cmHarrisFullChartScalar (a : positiveRealScalars) :
    chart (z a).val = z∞ a.val := by
  apply (chart).symm.injective
  change (chart).symm (chart (z a).val) = cmHarrisRealPoint D C (z∞ a.val)
  rw [MulEquiv.symm_apply_apply, cmHarrisRealPoint_splitScalar]
  rfl

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    [Module.Finite ℚ A] [NumberField K] in
private theorem frameAtOrigin_congr {q : ℕ} {α β : V → V [⋀^Fin q]→L[ℝ] Vc}
    (he : α (o).val = β (o).val) (x : Fin q → 𝔤¹) :
    harrisFrameCochain («d» := d) e q α x (1 : G¹) =
      harrisFrameCochain («d» := d) e q β x (1 : G¹) := by
  let atOne (f : V → V [⋀^Fin q]→L[ℝ] Vc) : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] Wℂ :=
    (LinearMap.proj (1 : G¹)).compAlternatingMap (harrisFrameCochain e q f)
  have h : atOne α = atOne β := by
    refine (RF).alternating_ext (N' := Wℂ) fun y => ?_
    have hy : (fun i => (RF).incl (y i)) =
        fun i => harrisUnitaryLieModelInclusion n I d (y i) := rfl
    simp only [atOne, LinearMap.compAlternatingMap_apply, LinearMap.proj_apply,
      hy, harrisFrameCochain_apply_incl, one_smul, he]
  exact congrArg (fun f : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] Wℂ => f x) h

/-- Changing a frame by a positive scalar leaves twisted origin evaluation unchanged. -/
theorem cmHarrisFullOriginAlternating_scalar {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (a : positiveRealScalars) (Y : Fin q → D.complexLieAlgebra) :
    Eval (t * z∞ a.val) g (c s Y) = Eval t g (c s Y) := by
  let b := harrisPositiveSimilitudeEquiv n I d (a, 1)
  have hb : b.val = z∞ a.val := by
    simp only [b, harrisPositiveSimilitudeEquiv_apply, _root_.map_one, mul_one]
  have hp : harrisPositiveUnitaryProjection b = 1 :=
    congrArg Prod.snd ((harrisPositiveSimilitudeEquiv n I d).symm_apply_apply ((a, 1) :
      Units.posSubgroup ℝ × G¹))
  have horigin : cmHarrisFullSectionSlice D C U ρ s (t * b.val) g (o).val =
      cmHarrisFullSectionSlice D C U ρ s t g (o).val := by
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = fun i => harrisBallFrame (1 : G¹) (harrisBallLift I d (w i)).val :=
      funext fun i => (harrisBallFrame_one_harrisBallLift (w i)).symm
    rw [hw, cmHarrisFullSectionSlice_apply, cmHarrisFullSectionSlice_apply,
      cmHarrisFullSectionAt_frame, hp, one_smul]
  rw [← hb, cmHarrisFullOriginAlternating_twistedEval, cmHarrisFullOriginAlternating_twistedEval]
  exact congrArg e (frameAtOrigin_congr (K := K) (W := W) D C horigin _)

/-- The diagonal positive scalar fixes the values of the origin alternating map. -/
theorem cmHarrisFullOriginAlternating_stabilizerScalar {q : ℕ} (s : (Ω).X q)
    (a : positiveRealScalars) (Y : Fin q → D.complexLieAlgebra) :
    ρT (z a) (c s Y) = c s Y := by
  apply cmHarrisFullTwistedTensorEval_ext D C U ρ
  intro t g
  rw [cmHarrisFullTwistedTensorEval_stabilizer, cmHarrisFullChartScalar,
    cmHarrisFullOriginAlternating_scalar]

omit [IsCMField F] in
private theorem hasDerivAt_levelFunction_pointsExp (X : D.realLieAlgebra) (f : S)
    (x : D.AdelicPoints) :
    HasDerivAt (fun a : ℝ => f.1.1 (x.1 * D.pointsExp C (a • X), x.2))
      (((fixedLevelLieAction Kf (D.rationalLie C)
        (D.rationalFiniteAction_rationalLie C)) ((1 : ℂ) ⊗ₜ[ℝ] X) f).1.1 x) 0 := by
  let f₀ := D.rationalToSmooth f.1
  obtain ⟨O, F₀, hO, hx, hF₀, hloc⟩ := smoothFunctions_isSmoothIn f₀ x.2 x.1
  change HasDerivAt (fun a : ℝ => f₀.val (x.1 * D.pointsExp C (a • X), x.2))
    ((D.rationalToSmooth (D.rationalLie C ((1 : ℂ) ⊗ₜ[ℝ] X) f.1)).val x) 0
  rw [rationalToSmooth_rationalLie, smoothLie_tmul, one_smul, smoothDerivative_apply_coe,
    D.rightDerivative_eq_of_localModel hO hF₀ hloc X hx]
  exact hasDerivAt_of_localModel hO hF₀ hloc X hx

omit [IsCMField F] [Module.Finite K W] in
private theorem hasDerivAt_cmHarrisFullTensorEval_pointsExp (X : D.realLieAlgebra)
    (u : S ⊗[ℂ] Wℂ) (x : D.AdelicPoints) (ℓ : Wℂ →ₗ[ℂ] ℂ) :
    HasDerivAt (fun a : ℝ => ℓ (D.coefficientRepresentation ρ (D.pointsExp C (a • X))
      (cmHarrisFullTensorEval D U (x.1 * D.pointsExp C (a • X), x.2) u)))
      (ℓ (cmHarrisFullTensorEval D U x (πT ((1 : ℂ) ⊗ₜ[ℝ] X) u))) 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul f w =>
    have hf := hasDerivAt_levelFunction_pointsExp D C U X f x
    have hw := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ X ℓ w
    simpa only [cmHarrisFullTensorLieAction, lieTensorRepresentation_tmul,
      cmHarrisFullTensorEval_tmul, map_smul, map_add, smul_eq_mul, zero_smul, pointsExp_zero,
      _root_.map_one, mul_one, Module.End.one_apply, add_comm] using hf.fun_mul hw
  | add v w hv hw =>
    simpa only [map_add] using hv.fun_add hw

/-- The split scalar Lie generator annihilates the values of the origin alternating map. -/
theorem cmHarrisFullOriginAlternating_lieScalar {q : ℕ} (s : (Ω).X q)
    (Y : Fin q → D.complexLieAlgebra) :
    πT Z (c s Y) = 0 := by
  apply cmHarrisFullTwistedTensorEval_ext D C U ρ
  intro t g
  rw [map_zero]
  funext i
  let x : D.AdelicPoints := (cmHarrisRealPoint D C t, g)
  let ℓ : Wℂ →ₗ[ℂ] ℂ := (LinearMap.proj i).comp ((e).toLinearMap.comp (ρℝ t))
  have hd := hasDerivAt_cmHarrisFullTensorEval_pointsExp D C U ρ
    D.positiveRealScalarLieGenerator (c s Y) x ℓ
  have hcurve (a : ℝ) :
      ℓ (D.coefficientRepresentation ρ (D.pointsExp C (a • D.positiveRealScalarLieGenerator))
        (cmHarrisFullTensorEval D U (x.1 * D.pointsExp C (a • D.positiveRealScalarLieGenerator),
          x.2) (c s Y))) = Eval t g (c s Y) i := by
    rw [D.pointsExp_positiveRealScalarLieGenerator C, ← cmHarrisRealPoint_splitScalar D C,
      coefficientRepresentation_cmHarrisRealPoint D C]
    change e (ρℝ t (ρℝ (z∞ (positiveRealScalarExp a).val)
      (cmHarrisFullTensorEval D U
        (cmHarrisRealPoint D C t * cmHarrisRealPoint D C (z∞ (positiveRealScalarExp a).val), g)
        (c s Y)))) i = _
    rw [← cmHarrisRealPoint_mul, ← Module.End.mul_apply, ← _root_.map_mul]
    exact congrFun (cmHarrisFullOriginAlternating_scalar D C U ρ s t g (positiveRealScalarExp a) Y) i
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun a => (hcurve a).symm)).unique
    (hasDerivAt_const (0 : ℝ) (Eval t g (c s Y) i))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
