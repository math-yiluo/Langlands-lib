import Langlands.Shimura.PEL.HarrisTaylorCMFullSmoothSlices
import Langlands.Shimura.PEL.HarrisTaylorCMCochainForms
import Langlands.Shimura.PEL.HarrisTaylorCMNaturalRelativeComparison
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Evaluation of fixed-level smooth Harris CM functions with coefficients -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.Shimura.Coefficients

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [Algebra K ℂ] [AddCommGroup W] [Module K W]

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Kf(" U ")" => (inverseOpposite (U).obj).subgroup
local notation "S(" U ")" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "Vc" => (CoefficientIndex K W → ℂ)

/-- Point evaluation of a tensor of a fixed-level smooth function with a coefficient. -/
def cmHarrisFullTensorEval (x : D.AdelicPoints) : (S(U) ⊗[ℂ] Wℂ) →ₗ[ℂ] Wℂ :=
  let eval : S(U) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.1.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (TensorProduct.lid ℂ Wℂ).toLinearMap.comp (TensorProduct.map eval LinearMap.id)

@[simp]
theorem cmHarrisFullTensorEval_tmul (x : D.AdelicPoints) (f : S(U)) (w : Wℂ) :
    cmHarrisFullTensorEval D U x (f ⊗ₜ[ℂ] w) = f.1.1 x • w := by
  simp [cmHarrisFullTensorEval]

section Coordinates

variable [Module.Finite K W]

/-- A tensor with finite dimensional coefficients is a tuple of fixed-level functions. -/
def cmHarrisFullTensorCoordinates : (S(U) ⊗[ℂ] Wℂ) ≃ₗ[ℂ] (CoefficientIndex K W → S(U)) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ S(U)) (cmHarrisCoefficientCoordinates K W)).trans
    ((TensorProduct.piRight ℂ ℂ S(U) (fun _ : CoefficientIndex K W => ℂ)).trans
      (LinearEquiv.piCongrRight fun _ => TensorProduct.rid ℂ S(U)))

theorem cmHarrisFullTensorCoordinates_tmul (f : S(U)) (w : Wℂ) (i : CoefficientIndex K W) :
    cmHarrisFullTensorCoordinates D U (f ⊗ₜ[ℂ] w) i =
      cmHarrisCoefficientCoordinates K W w i • f := by
  simp [cmHarrisFullTensorCoordinates]

/-- Tensor evaluation in each coefficient coordinate is scalar function evaluation. -/
theorem cmHarrisFullTensorEval_coordinate (x : D.AdelicPoints)
    (z : S(U) ⊗[ℂ] Wℂ) (i : CoefficientIndex K W) :
    cmHarrisCoefficientCoordinates K W (cmHarrisFullTensorEval D U x z) i =
      (cmHarrisFullTensorCoordinates D U z i).1.1 x := by
  induction z using TensorProduct.inductionOn with
  | tmul f w =>
    rw [cmHarrisFullTensorEval_tmul, cmHarrisFullTensorCoordinates_tmul, map_smul]
    exact mul_comm _ _
  | add z z' hz hz' =>
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) hz hz'

/-- The point evaluations determine the tensor. -/
theorem cmHarrisFullTensorEval_injective :
    Function.Injective (fun z : S(U) ⊗[ℂ] Wℂ => fun x => cmHarrisFullTensorEval D U x z) := by
  intro z z' h
  apply (cmHarrisFullTensorCoordinates D U).injective
  funext i
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [← cmHarrisFullTensorEval_coordinate, ← cmHarrisFullTensorEval_coordinate]
  exact congrArg (fun w : Wℂ => cmHarrisCoefficientCoordinates K W w i) (congrFun h x)

end Coordinates

/-- Evaluating a tensor is unchanged by the right level action. -/
theorem cmHarrisFullTensorEval_mul_level (x : D.AdelicPoints) (k : Kf(U))
    (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTensorEval D U (x.1, x.2 * k.val) z = cmHarrisFullTensorEval D U x z := by
  induction z using TensorProduct.inductionOn with
  | tmul f w => simp only [cmHarrisFullTensorEval_tmul, cmHarrisFullLevelFunction_mul_level]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Evaluating a tensor is unchanged by left rational translation. -/
theorem cmHarrisFullTensorEval_rational (γ : (σ).similitudes) (x : D.AdelicPoints)
    (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTensorEval D U (D.rationalDiagonal γ * x) z = cmHarrisFullTensorEval D U x z := by
  induction z using TensorProduct.inductionOn with
  | tmul f w => simp only [cmHarrisFullTensorEval_tmul, cmHarrisFullLevelFunction_rational]
  | add z z' hz hz' => simp only [map_add, hz, hz']

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "Gℝ" => HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished

/-- The linear map on fixed-level functions given by ordinary finite right translation. -/
abbrev cmHarrisFullLevelTranslate (U' : SmallCMLevel D) (a : Gf)
    (ha : ∀ k ∈ Kf(U'), a⁻¹ * k * a ∈ Kf(U)) : S(U) →ₗ[ℂ] S(U') :=
  (fixedLevelTranslate (D.rationalKAction C) (D.rationalLie C)
    (D.rationalFiniteAction_rationalKAction C) (D.rationalFiniteAction_rationalLie C) a ha).1

/-- Evaluation after finite translation amounts to right translation of the finite argument. -/
theorem cmHarrisFullTensorEval_translate (U' : SmallCMLevel D) (a : Gf)
    (ha : ∀ k ∈ Kf(U'), a⁻¹ * k * a ∈ Kf(U)) (x : D.AdelicPoints) (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTensorEval D U' x
      (TensorProduct.map (cmHarrisFullLevelTranslate D U C U' a ha) LinearMap.id z) =
        cmHarrisFullTensorEval D U (x.1, x.2 * a) z := by
  induction z using TensorProduct.inductionOn with
  | tmul f w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, cmHarrisFullTensorEval_tmul]
    change (D.finiteTranslation a (D.rationalToSmooth f.1)).val x • w = _
    rw [D.finiteTranslation_apply_coe]
    rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

variable [NumberField K] (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  [Module.Finite K W]

/-- Twisted evaluation applies the real coefficient action after evaluating the tensor. -/
def cmHarrisFullTwistedTensorEval (t : Gℝ) (g : Gf) : (S(U) ⊗[ℂ] Wℂ) →ₗ[ℂ] Vc :=
  (cmHarrisCoefficientCoordinates K W).toLinearMap.comp
    ((cmHarrisRealCoefficientRep D C ρ t).comp
      (cmHarrisFullTensorEval D U (cmHarrisRealPoint D C t, g)))

theorem cmHarrisFullTwistedTensorEval_mul_level (t : Gℝ) (g : Gf) (k : Kf(U))
    (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTwistedTensorEval D U C ρ t (g * k.val) z =
      cmHarrisFullTwistedTensorEval D U C ρ t g z := by
  simp only [cmHarrisFullTwistedTensorEval, LinearMap.comp_apply]
  rw [cmHarrisFullTensorEval_mul_level D U (cmHarrisRealPoint D C t, g) k z]

/-- The real coefficient twist commutes with finite right translation. -/
theorem cmHarrisFullTwistedTensorEval_translate (U' : SmallCMLevel D) (a : Gf)
    (ha : ∀ k ∈ Kf(U'), a⁻¹ * k * a ∈ Kf(U)) (t : Gℝ) (g : Gf)
    (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTwistedTensorEval D U' C ρ t g
      (TensorProduct.map (cmHarrisFullLevelTranslate D U C U' a ha) LinearMap.id z) =
        cmHarrisFullTwistedTensorEval D U C ρ t (g * a) z := by
  simp only [cmHarrisFullTwistedTensorEval, LinearMap.comp_apply]
  rw [cmHarrisFullTensorEval_translate D U C U' a ha (cmHarrisRealPoint D C t, g) z]

variable [IsCMField F]

/-- Twisted evaluation transforms by the rational coefficient action. -/
theorem cmHarrisFullTwistedTensorEval_rational (γ : (σ).similitudes)
    (t : Gℝ) (g : Gf) (z : S(U) ⊗[ℂ] Wℂ) :
    cmHarrisFullTwistedTensorEval D U C ρ (C.rationalMap γ * t) ((σ).finiteAdelicDiagonal γ * g) z =
      cmHarrisComplexCoefficientAction D ρ γ (cmHarrisFullTwistedTensorEval D U C ρ t g z) := by
  have hr : cmHarrisRealPoint D C (C.rationalMap γ) = (σ).diagonalPoints ℝ γ := by
    rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
    exact cmHarrisRealPoint_chart D C _
  have hx : (cmHarrisRealPoint D C (C.rationalMap γ * t), (σ).finiteAdelicDiagonal γ * g) =
      D.rationalDiagonal γ * (cmHarrisRealPoint D C t, g) := by
    rw [cmHarrisRealPoint_mul, hr]
    rfl
  simp only [cmHarrisFullTwistedTensorEval, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hx, cmHarrisFullTensorEval_rational, _root_.map_mul, Module.End.mul_apply,
    cmHarrisCoefficientCoordinates_rational]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
