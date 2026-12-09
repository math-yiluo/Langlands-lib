import Langlands.Shimura.PEL.HarrisSmallInfinitesimalCharacter

/-! # Smooth adelic functions on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal Langlands.Global _root_.Algebra
open scoped TensorProduct

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₀ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ

/-- The point homeomorphism on the finite adelic groups. -/
abbrev finiteAdelicHomeomorph : (σ₀).FiniteAdelicPoints ≃ₜ* (σ).FiniteAdelicPoints :=
  S.pointHomeomorph (FiniteAdeles ℚ)

/-- The product of the real and finite adelic point comparisons. -/
def adelicEquiv : S.datum.AdelicPoints ≃* D.AdelicPoints :=
  (S.pointEquiv ℝ).prodCongr (S.finiteAdelicHomeomorph.toMulEquiv)

@[simp]
theorem adelicEquiv_rationalDiagonal (γ : (σ₀).similitudes) :
    S.adelicEquiv (S.datum.rationalDiagonal γ) = D.rationalDiagonal (S.rationalSimilitudesEquiv γ) :=
  Prod.ext (S.pointEquiv_diagonal ℝ γ) (S.pointEquiv_diagonal (FiniteAdeles ℚ) γ)

/-- A smooth function on a small presentation is smooth on the original real group. -/
theorem isSmoothReal_comp_pointEquiv_symm {f : G₀ → ℂ} (hf : (σ₀).IsSmoothReal f) :
    (σ).IsSmoothReal (f ∘ (S.pointEquiv ℝ).symm) := by
  intro d c g
  let c₀ := (S.rationalTensorEquiv ℝ).toLinearEquiv.trans c
  have hc (p : G₀) : c (S.pointEquiv ℝ p).realElement = c₀ p.realElement := by
    rw [S.pointEquiv_realElement]
    rfl
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf d c₀ ((S.pointEquiv ℝ).symm g)
  have hsymm (p : G) : c₀ ((S.pointEquiv ℝ).symm p).realElement = c p.realElement := by
    rw [← hc, MulEquiv.apply_symm_apply]
  exact ⟨Ω, F, hΩ, hsymm g ▸ hg, hF, fun p hp => by
    simpa only [Function.comp_apply, hsymm] using
      hfF ((S.pointEquiv ℝ).symm p) ((hsymm p).symm ▸ hp)⟩

/-- Precomposition with the inverse adelic point equivalence identifies the smooth functions. -/
def smoothFunctionsEquiv : S.datum.smoothFunctions ≃ₗ[ℂ] D.smoothFunctions where
  toFun f := ⟨f.val ∘ S.adelicEquiv.symm, fun y =>
    S.isSmoothReal_comp_pointEquiv_symm (f.property (S.finiteAdelicHomeomorph.symm y))⟩
  invFun f := ⟨f.val ∘ S.adelicEquiv, fun y =>
    S.isSmoothReal_comp_pointEquiv (f.property (S.finiteAdelicHomeomorph y))⟩
  left_inv f := Subtype.ext (funext fun p => congrArg f.val (S.adelicEquiv.symm_apply_apply p))
  right_inv f := Subtype.ext (funext fun p => congrArg f.val (S.adelicEquiv.apply_symm_apply p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem smoothFunctionsEquiv_apply (f : S.datum.smoothFunctions) (p : S.datum.AdelicPoints) :
    (S.smoothFunctionsEquiv f).val (S.adelicEquiv p) = f.val p :=
  congrArg f.val (S.adelicEquiv.symm_apply_apply p)

theorem smoothFunctionsEquiv_translation (p : S.datum.AdelicPoints) (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.smoothTranslation p f) =
      D.smoothTranslation (S.adelicEquiv p) (S.smoothFunctionsEquiv f) := by
  apply Subtype.ext
  funext q
  obtain ⟨q, rfl⟩ := S.adelicEquiv.surjective q
  rw [S.smoothFunctionsEquiv_apply, S.datum.smoothTranslation_apply_coe,
    D.smoothTranslation_apply_coe, ← map_mul, S.smoothFunctionsEquiv_apply]

variable [IsScalarTower E F A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "C₀" => S.charts C

theorem smoothFunctionsEquiv_derivative (X : S.datum.realLieAlgebra) (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.smoothDerivative C₀ X f) =
      D.smoothDerivative C (S.realLieEquiv X) (S.smoothFunctionsEquiv f) := by
  apply Subtype.ext
  funext q
  obtain ⟨⟨g, y⟩, rfl⟩ := S.adelicEquiv.surjective q
  rw [S.smoothFunctionsEquiv_apply, S.datum.smoothDerivative_apply_coe, D.smoothDerivative_apply_coe]
  unfold CentralSimpleUnitaryData.rightDerivative
  congr 1
  funext t
  change f.val (g * S.datum.pointsExp C₀ (t • X), y) =
    (S.smoothFunctionsEquiv f).val
      (S.pointEquiv ℝ g * D.pointsExp C (t • S.realLieEquiv X), S.finiteAdelicHomeomorph y)
  rw [← map_smul, ← S.pointEquiv_pointsExp C, ← map_mul]
  exact (S.smoothFunctionsEquiv_apply f (g * S.datum.pointsExp C₀ (t • X), y)).symm

theorem smoothFunctionsEquiv_lie (X : S.datum.complexLieAlgebra) (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.smoothLie C₀ X f) =
      D.smoothLie C (S.complexLieEquiv X) (S.smoothFunctionsEquiv f) := by
  change S.smoothFunctionsEquiv (S.datum.smoothLinear C₀ X f) =
    D.smoothLinear C (S.complexLieEquiv X) (S.smoothFunctionsEquiv f)
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [S.complexLieEquiv_tmul, CentralSimpleUnitaryData.smoothLinear_tmul,
      LinearMap.smul_apply, map_smul, S.smoothFunctionsEquiv_derivative C]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

theorem smoothFunctionsEquiv_enveloping (z : S.datum.EnvelopingAlgebra) (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.envelopingAction C₀ z f) =
      D.envelopingAction C (S.envelopingEquiv z) (S.smoothFunctionsEquiv f) := by
  have h := S.envelopingEquiv_lift_intertwines (S.datum.smoothLie C₀) (D.smoothLie C)
    S.smoothFunctionsEquiv (S.smoothFunctionsEquiv_lie C) z
  have hf := LinearMap.congr_fun h (S.smoothFunctionsEquiv f)
  change S.smoothFunctionsEquiv (S.datum.envelopingAction C₀ z
      (S.smoothFunctionsEquiv.symm (S.smoothFunctionsEquiv f))) = _
    at hf
  rwa [LinearEquiv.symm_apply_apply] at hf

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
