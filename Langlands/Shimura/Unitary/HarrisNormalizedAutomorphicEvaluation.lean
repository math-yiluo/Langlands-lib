import Langlands.Shimura.Unitary.HarrisAutomorphicChartPointRestriction
import Langlands.Shimura.Unitary.HarrisNormalizedSmoothTransport

/-! # Evaluation of automorphic tensors in the real sign frames -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra KottwitzReal
open scoped Classical TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "j" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion
local notation "c" => C.realSimilitudesHomeomorph

/-- Choose a chart representative whose real coordinate is the chosen representative
of its real sign class. -/
def normalizedSignChartRepresentative (U : CompactOpenLevel Gf) (i : D.NormalizedChartIndex U) :
    G₁ × Gf :=
  let s : D.NormalizedRealSign := (D.normalizedLevelPoint U i.out).1
  (s.out, i.out.2)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The sign frame represents the same normalized double coset. -/
theorem normalizedSignChartRepresentative_mk (U : CompactOpenLevel Gf) (i : D.NormalizedChartIndex U) :
    DoubleCoset.mk D.normalizedRationalDiagonal.range (D.normalizedLevelOpen U).toSubgroup
      (D.normalizedSignChartRepresentative U i) = i := by
  let x := D.normalizedSignChartRepresentative U i
  have hx : D.normalizedLevelPoint U i.out = D.normalizedLevelPoint U x := by
    apply Prod.ext
    · exact (QuotientGroup.out_eq' ((D.normalizedLevelPoint U i.out).1)).symm
    · rfl
  let k : D.normalizedLevelOpen U := ⟨i.out⁻¹ * x, (D.normalizedLevelPoint_eq U _ _).mp hx⟩
  have hk : i.out * k.val = x := mul_inv_cancel_left _ _
  change DoubleCoset.mk D.normalizedRationalDiagonal.range
    (D.normalizedLevelOpen U).toSubgroup x = i
  rw [← hk, DoubleCoset.mk_mul_mem k, DoubleCoset.out_eq']

/-- The unitary coordinate in a real sign frame, viewed as a real similitude. -/
def normalizedRealFrame (s : D.NormalizedRealSign) (u : Gᵘ) : (σ).Points ℝ :=
  s.out.val * (c).symm (j u)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The real transition acts on the unitary coordinate by left multiplication. -/
theorem normalizedRealFrame_transition (a : G₁) (s : D.NormalizedRealSign) (u : Gᵘ) :
    D.normalizedRealFrame C (a • s) (D.normalizedRealTransition C a s * u) =
      a.val * D.normalizedRealFrame C s u := by
  apply (c).injective
  simp only [normalizedRealFrame, _root_.map_mul, ContinuousMulEquiv.apply_symm_apply,
    D.normalizedRealTransition_inclusion]
  group

variable (χ : positiveRealScalars →* ℂˣ) (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "Aχ" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ)
  (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ) U.subgroup

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _
private local instance : AddCommGroup Forms := Submodule.addCommGroup _

include C χ U in
/-- Evaluation of a tensor at a real and finite point, with the coefficient
multiplied by the real point. -/
def normalizedAutomorphicEval (τ : Representation ℂ (D.rationalInvolution.Points ℝ) W)
    (x : D.AdelicPoints) : Forms ⊗[ℂ] W →ₗ[ℂ] W := by
  let l : Forms →ₗ[ℂ] W →ₗ[ℂ] W :=
    { toFun := fun f => f.val.val.val x • τ x.1
      map_add' := fun f g => add_smul (f.val.val.val x) (g.val.val.val x) (τ x.1)
      map_smul' := fun a f => mul_smul a (f.val.val.val x) (τ x.1) }
  exact TensorProduct.lift l

variable (τ : Representation ℂ (D.rationalInvolution.Points ℝ) W)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The evaluation formula on pure tensors. -/
theorem normalizedAutomorphicEval_tmul (x : D.AdelicPoints) (f : Forms) (w : W) :
    D.normalizedAutomorphicEval C χ U τ x (f ⊗ₜ w) = f.val.val.val x • τ x.1 w := rfl

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Evaluation is invariant under the finite right level. -/
theorem normalizedAutomorphicEval_finite_mul (x : D.AdelicPoints) (k : U.subgroup) :
    D.normalizedAutomorphicEval C χ U τ (x.1, x.2 * k.val) =
      D.normalizedAutomorphicEval C χ U τ x := by
  apply TensorProduct.ext'
  intro f w
  simp only [normalizedAutomorphicEval_tmul, D.harrisChartForm_finite_mul C χ U f k x]

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The rational diagonal acts on evaluation by its real coefficient action. -/
theorem normalizedAutomorphicEval_rational (γ : Gℚ) (x : D.AdelicPoints) :
    D.normalizedAutomorphicEval C χ U τ (D.rationalDiagonal γ * x) =
      τ ((σ).diagonalPoints ℝ γ) ∘ₗ D.normalizedAutomorphicEval C χ U τ x := by
  apply TensorProduct.ext'
  intro f w
  simp only [normalizedAutomorphicEval_tmul, LinearMap.comp_apply, D.harrisChartForm_rational_mul]
  change f.val.val.val x • τ ((σ).diagonalPoints ℝ γ * x.1) w =
    τ ((σ).diagonalPoints ℝ γ) (f.val.val.val x • τ x.1 w)
  rw [_root_.map_mul, Module.End.mul_apply, _root_.map_smul]

variable (hτ : ∀ (a : positiveRealScalars) (w : W),
  τ (scalarPoint D.rationalInvolution a.val) w = (χ a : ℂ)⁻¹ • w)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
include hτ in
/-- Inverse central characters make evaluation invariant under real positive scaling. -/
theorem normalizedAutomorphicEval_scalar (a : positiveRealScalars) (x : D.AdelicPoints) :
    D.normalizedAutomorphicEval C χ U τ (x.1 * scalarPoint σ a.val, x.2) =
      D.normalizedAutomorphicEval C χ U τ x := by
  apply TensorProduct.ext'
  intro f w
  simp only [normalizedAutomorphicEval_tmul, D.automorphicPositiveRealScalar_apply C χ f.val a x,
    _root_.map_mul, Module.End.mul_apply, hτ, _root_.map_smul, smul_smul]
  rw [mul_assoc, mul_comm (f.val.val.val x), ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (χ a)),
    one_mul]

omit [IsScalarTower ℚ F A] in
include hτ in
/-- Rational transport on the real frames and finite variable intertwines
evaluation with the coefficient action. -/
theorem normalizedAutomorphicEval_transition (γ : Gℚ) (s : D.NormalizedRealSign)
    (u : Gᵘ) (g : Gf) :
    D.normalizedAutomorphicEval C χ U τ
        (D.normalizedRealFrame C ((D.normalizedRationalDiagonal γ).1 • s)
          (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1 s * u),
          (σ).finiteAdelicDiagonal γ * g) =
      τ ((σ).diagonalPoints ℝ γ) ∘ₗ
        D.normalizedAutomorphicEval C χ U τ (D.normalizedRealFrame C s u, g) := by
  rw [D.normalizedRealFrame_transition]
  let z := (σ).diagonalPoints ℝ γ
  let a : positiveRealScalars := ⟨scale σ z, scale_mem_positiveRealScalars σ z⟩
  let x : D.AdelicPoints := (D.normalizedRealFrame C s u, g)
  let y : D.AdelicPoints :=
    ((normalized σ z).val * x.1, (σ).finiteAdelicDiagonal γ * x.2)
  change D.normalizedAutomorphicEval C χ U τ y = τ z ∘ₗ D.normalizedAutomorphicEval C χ U τ x
  have hy : (y.1 * scalarPoint σ a.val, y.2) = D.rationalDiagonal γ * x := by
    apply Prod.ext
    · change y.1 * scalarPoint σ a.val = z * x.1
      have hcomm : y.1 * scalarPoint σ a.val = scalarPoint σ a.val * y.1 :=
        (Subgroup.mem_center_iff.mp (scalarCentral σ a.val).property) y.1
      rw [hcomm]
      change scalarPoint σ (scale σ z) * ((normalized σ z).val * x.1) = z * x.1
      rw [← mul_assoc, scalarPoint_mul_normalized]
    · rfl
  rw [← D.normalizedAutomorphicEval_scalar C χ U τ hτ a y, hy,
    D.normalizedAutomorphicEval_rational]

end Langlands.Shimura.CentralSimpleUnitaryData
