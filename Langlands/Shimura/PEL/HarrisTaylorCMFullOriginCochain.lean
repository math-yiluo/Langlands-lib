import Langlands.Shimura.PEL.HarrisTaylorCMFullCoefficientSmooth
import Langlands.Shimura.PEL.HarrisTaylorCMFullTensorEvaluation
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology

/-! # The alternating map obtained by evaluating a global form at the origin -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution Langlands.Archimedean
  Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.Coefficients
open Langlands.Sheaf.Equivariant SmoothFormComplex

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
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "σ" => D.rationalInvolution
local notation "Γ" => (σ).similitudes
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Sℝ" => HarrisUnitaryLieModel n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "RF" => harrisUnitaryLieRealForm n I d
local notation "î" => harrisUnitaryLieModelInclusion n I d
local notation "p" => D.actualUnitaryPairProjection C (Nat.succ_pos r)
local notation "Wℂ" => ℂ ⊗[K] W
local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "ρℝ" => cmHarrisRealCoefficientRep D C ρ

local instance cmHarrisFullOriginCochainFintypeEmb : Fintype I := Fintype.ofFinite I

/-- In a translated ball frame, extend origin evaluation complex linearly in the norm-one
Lie arguments and undo the coefficient action of the frame. -/
def cmHarrisFullOriginFrame {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) :
    𝔤¹ [⋀^Fin q]→ₗ[ℂ] Wℂ :=
  ((ρℝ t⁻¹).comp (LinearMap.proj (1 : G¹))).compAlternatingMap
    (harrisFrameCochain e q (cmHarrisFullSectionSlice D C U ρ s t g))

omit [IsCMField F] in
theorem cmHarrisFullOriginFrame_apply_incl {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (Y : Fin q → Sℝ) :
    cmHarrisFullOriginFrame D C U ρ s t g (fun i => î (Y i)) =
      cmHarrisFullUntwistedOrigin D C U ρ s t g (fun i => (Y i).val) := by
  simp only [cmHarrisFullOriginFrame, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, harrisFrameCochain_apply_incl, one_smul,
    cmHarrisFullSectionSlice_apply, cmHarrisFullUntwistedOrigin, cmHarrisFullOriginValue]

omit [IsCMField F] in
/-- Rational translation of the frame and finite point, followed by level translation, leaves
the untwisted origin map unchanged. -/
theorem cmHarrisFullOriginFrame_translations {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (γ : Γ) (k : Kf) :
    cmHarrisFullOriginFrame D C U ρ s (C.rationalMap γ * t)
      ((σ).finiteAdelicDiagonal γ * g * k.val⁻¹) = cmHarrisFullOriginFrame D C U ρ s t g := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply (RF).multilinear_ext
  intro Y
  change cmHarrisFullOriginFrame D C U ρ s (C.rationalMap γ * t)
    ((σ).finiteAdelicDiagonal γ * g * k.val⁻¹) (fun i => î (Y i)) =
      cmHarrisFullOriginFrame D C U ρ s t g (fun i => î (Y i))
  simp only [cmHarrisFullOriginFrame_apply_incl, cmHarrisFullUntwistedOrigin, cmHarrisFullOriginValue,
    cmHarrisFullSectionAt_translations, mul_inv_rev, _root_.map_mul, Module.End.mul_apply]
  congr 1
  let z := cmHarrisFullOriginValue D C U ρ s t g (fun i => (Y i).val)
  have hz : e (ρℝ (C.rationalMap γ) ((e).symm z)) =
      cmHarrisComplexCoefficientAction D ρ γ z := by
    rw [cmHarrisCoefficientCoordinates_rational, LinearEquiv.apply_symm_apply]
  change ρℝ (C.rationalMap γ)⁻¹ ((e).symm (cmHarrisComplexCoefficientAction D ρ γ z)) = (e).symm z
  rw [← hz, LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← _root_.map_mul,
    inv_mul_cancel, _root_.map_one, Module.End.one_apply]

private def originCoordinate {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W) :
    𝔤¹ [⋀^Fin q]→ₗ[ℂ] (D.AdelicPoints → ℂ) :=
  AlternatingMap.pi fun x =>
    ((LinearMap.proj i).comp (e).toLinearMap).compAlternatingMap
      (cmHarrisFullOriginFrame D C U ρ s (chart x.1) x.2)

omit [IsCMField F] in
private theorem originCoordinate_apply {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W)
    (Y : Fin q → 𝔤¹) (x : D.AdelicPoints) :
    originCoordinate D C U ρ s i Y x =
      e (cmHarrisFullOriginFrame D C U ρ s (chart x.1) x.2 Y) i := rfl

private theorem originCoordinate_smooth {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W)
    (Y : Fin q → 𝔤¹) : originCoordinate D C U ρ s i Y ∈ D.smoothFunctions := by
  refine (RF).multilinear_mem (originCoordinate D C U ρ s i).toMultilinearMap
    D.smoothFunctions (fun y => ?_) Y
  apply (D.mem_smoothFunctions_iff _).mpr
  intro g
  simpa only [AlternatingMap.coe_multilinearMap, originCoordinate_apply, harrisUnitaryLieRealForm_incl,
    cmHarrisFullOriginFrame_apply_incl] using
    isSmoothReal_cmHarrisFullUntwistedOrigin D C U ρ s g (fun j => (y j).val) i

omit [IsCMField F] in
private theorem originCoordinate_rational {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W)
    (Y : Fin q → 𝔤¹) (γ : Γ) (x : D.AdelicPoints) :
    originCoordinate D C U ρ s i Y (D.rationalDiagonal γ * x) =
      originCoordinate D C U ρ s i Y x := by
  have hr : chart ((D.rationalDiagonal γ * x).1) = C.rationalMap γ * chart x.1 := by
    change chart ((σ).diagonalPoints ℝ γ * x.1) = _
    have h := DFunLike.congr_fun (C.realSimilitudesEquiv_diagonal D.totallyRealBasis) γ
    change chart ((σ).diagonalPoints ℝ γ) = C.rationalMap γ at h
    exact (chart).map_mul _ _ |>.trans (congrArg (· * chart x.1) h)
  have ht := cmHarrisFullOriginFrame_translations D C U ρ s (chart x.1) x.2 γ (1 : Kf)
  simp only [Subgroup.coe_one, inv_one, mul_one] at ht
  simp only [originCoordinate_apply, hr]
  change e (cmHarrisFullOriginFrame D C U ρ s (C.rationalMap γ * chart x.1)
    ((σ).finiteAdelicDiagonal γ * x.2) Y) i = _
  rw [ht]

omit [IsCMField F] in
private theorem originCoordinate_level {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W)
    (Y : Fin q → 𝔤¹) (k : Kf) (x : D.AdelicPoints) :
    originCoordinate D C U ρ s i Y (x.1, x.2 * k.val) =
      originCoordinate D C U ρ s i Y x := by
  have ht := cmHarrisFullOriginFrame_translations D C U ρ s (chart x.1) x.2 (1 : Γ) k⁻¹
  simp only [_root_.map_one, one_mul, Subgroup.coe_inv, inv_inv] at ht
  simp only [originCoordinate_apply, ht]

private def originLevelCoordinates {q : ℕ} (s : (Ω).X q) (i : CoefficientIndex K W) :
    𝔤¹ [⋀^Fin q]→ₗ[ℂ] S :=
  let a := (originCoordinate D C U ρ s i).codRestrict D.rationalSmoothFunctions fun Y =>
    (D.mem_rationalSmoothFunctions_iff _).mpr
      ⟨originCoordinate_smooth D C U ρ s i Y, originCoordinate_rational D C U ρ s i Y⟩
  a.codRestrict S fun Y =>
    (cmHarrisFullLevelFunctionMk D U (originCoordinate D C U ρ s i Y)
      (originCoordinate_smooth D C U ρ s i Y) (originCoordinate_rational D C U ρ s i Y)
      (originCoordinate_level D C U ρ s i Y)).2

/-- The alternating map with fixed-level smooth coefficients attached to a global form by
origin evaluation. The Lie arguments are projected onto the norm-one summand. -/
def cmHarrisFullOriginAlternating {q : ℕ} (s : (Ω).X q) :
    D.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] (S ⊗[ℂ] Wℂ) :=
  (cmHarrisFullTensorCoordinates D U).symm.toLinearMap.compAlternatingMap
    ((AlternatingMap.pi (originLevelCoordinates D C U ρ s)).compLinearMap (p).lieHom.toLinearMap)

/-- Evaluating the reconstructed tensor recovers the untwisted value at the adelic point. -/
theorem cmHarrisFullOriginAlternating_eval {q : ℕ} (s : (Ω).X q) (x : D.AdelicPoints)
    (Y : Fin q → D.complexLieAlgebra) :
    cmHarrisFullTensorEval D U x (cmHarrisFullOriginAlternating D C U ρ s Y) =
      cmHarrisFullOriginFrame D C U ρ s (chart x.1) x.2 (fun i => (p).lieHom (Y i)) := by
  apply (e).injective
  funext i
  rw [cmHarrisFullTensorEval_coordinate]
  simp only [cmHarrisFullOriginAlternating, LinearMap.compAlternatingMap_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- Twisted evaluation recovers the complex extension of the form's origin evaluation. -/
theorem cmHarrisFullOriginAlternating_twistedEval {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (Y : Fin q → D.complexLieAlgebra) :
    cmHarrisFullTwistedTensorEval D U C ρ t g (cmHarrisFullOriginAlternating D C U ρ s Y) =
      e (harrisFrameCochain e q (cmHarrisFullSectionSlice D C U ρ s t g)
        (fun i => (p).lieHom (Y i)) (1 : G¹)) := by
  change e (ρℝ t (cmHarrisFullTensorEval D U (cmHarrisRealPoint D C t, g)
    (cmHarrisFullOriginAlternating D C U ρ s Y))) = _
  rw [cmHarrisFullOriginAlternating_eval]
  change e (ρℝ t (cmHarrisFullOriginFrame D C U ρ s (chart (cmHarrisRealPoint D C t)) g
    (fun i => (p).lieHom (Y i)))) = _
  rw [show chart (cmHarrisRealPoint D C t) = t from (chart).apply_symm_apply t]
  simp only [cmHarrisFullOriginFrame, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [← Module.End.mul_apply, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Module.End.one_apply]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
