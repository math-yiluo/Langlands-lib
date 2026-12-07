import Langlands.LinearAlgebra.RealFormMultilinearExtension
import Langlands.Shimura.PEL.HarrisNormOneTemperedTangent
import Mathlib.Algebra.Lie.BaseChange

/-! # The complexified Lie algebra of the norm-one group -/

noncomputable section

open NumberField Algebra NormedSpace
open Langlands Langlands.Geometry.Manifold
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤" => GroupLieAlgebra I₁ G₁
local notation "τ" => harrisArchimedeanInvolution n I C.distinguished

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

private theorem adjoint_smul {ι : Type*} [DecidableEq ι] (m : ℕ) (d : ι)
    (c : ℂ) (X : ι → Matrix (Fin m) (Fin m) ℂ) :
    harrisArchimedeanInvolution m ι d (c • X) =
      star c • harrisArchimedeanInvolution m ι d X := by
  funext i
  let J := signatureMatrix m (if i = d then m - 1 else m)
  change J * star (c • X i) * J = star c • (J * star (X i) * J)
  rw [star_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

private def normOneMatrixRealPart : M →ₗ[ℝ] 𝔧 where
  toFun X := ⟨(2 : ℝ)⁻¹ • (X - τ X), by
    rw [mem_normOneMatrixLie_iff, (τ).apply_smul, map_sub (τ).linear]
    change (2 : ℝ)⁻¹ • (τ X - τ (τ X)) = -((2 : ℝ)⁻¹ • (X - τ X))
    rw [(τ).apply_apply, ← smul_neg, neg_sub]⟩
  map_add' X Y := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • (X + Y - τ (X + Y)) =
      (2 : ℝ)⁻¹ • (X - τ X) + (2 : ℝ)⁻¹ • (Y - τ Y)
    rw [(τ).apply_add, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • (c • X - τ (c • X)) = c • ((2 : ℝ)⁻¹ • (X - τ X))
    rw [(τ).apply_smul, ← smul_sub, smul_comm]

private theorem normOneMatrixRealPart_incl (Y : 𝔧) :
    normOneMatrixRealPart D C (Y : M) = Y := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • ((Y : M) - τ (Y : M)) = (Y : M)
  rw [(mem_normOneMatrixLie_iff D C).mp Y.property, sub_neg_eq_add, ← two_smul ℝ (Y : M),
    smul_smul]
  norm_num

private theorem normOneMatrixRealPart_I_incl (Y : 𝔧) :
    normOneMatrixRealPart D C (Complex.I • (Y : M)) = 0 := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • (Complex.I • (Y : M) - τ (Complex.I • (Y : M))) = 0
  rw [adjoint_smul, (mem_normOneMatrixLie_iff D C).mp Y.property, star_I,
    smul_neg, neg_smul, neg_neg, sub_self, smul_zero]

private def negIMul : M →ₗ[ℝ] M where
  toFun X := -Complex.I • X
  map_add' X Y := smul_add _ X Y
  map_smul' c X := (smul_comm c (-Complex.I) X).symm

/-- The skew model is a real form of the full complex matrix algebra. -/
def normOneMatrixRealForm : ComplexRealForm (↥𝔧) M where
  incl := (𝔧).subtype
  re := normOneMatrixRealPart D C
  im := normOneMatrixRealPart D C ∘ₗ negIMul
  incl_re_add_I_smul_incl_im X := by
    change (2 : ℝ)⁻¹ • (X - τ X) +
      Complex.I • ((2 : ℝ)⁻¹ • (-Complex.I • X - τ (-Complex.I • X))) = X
    rw [adjoint_smul, star_neg, star_I, neg_neg]
    funext i
    ext a b
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Complex.real_smul, neg_mul]
    push_cast
    linear_combination (-(X i a b + τ X i a b) / 2) * Complex.I_sq
  re_incl := normOneMatrixRealPart_incl D C
  im_incl Y := by
    change normOneMatrixRealPart D C (-Complex.I • (Y : M)) = 0
    rw [neg_smul, map_neg, normOneMatrixRealPart_I_incl, neg_zero]
  re_I_smul_incl := normOneMatrixRealPart_I_incl D C
  im_I_smul_incl Y := by
    change normOneMatrixRealPart D C (-Complex.I • (Complex.I • (Y : M))) = Y
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, normOneMatrixRealPart_incl]

private def normOneMatrixScalarExtension : ℂ ⊗[ℝ] ↥𝔧 →ₗ[ℂ] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z => z • (𝔧).subtype
      map_add' := fun z t => add_smul z t (𝔧).subtype
      map_smul' := fun z t => smul_assoc z t (𝔧).subtype }

private theorem normOneMatrixScalarExtension_tmul (z : ℂ) (X : 𝔧) :
    normOneMatrixScalarExtension D C (z ⊗ₜ[ℝ] X) = z • (X : M) := rfl

/-- Complex scalar extension of the tangent model is the full complex matrix space. -/
def normOneMatrixComplexification : (ℂ ⊗[ℝ] ↥𝔧) ≃ₗ[ℂ] M := by
  let P := normOneMatrixRealForm D C
  let f := normOneMatrixScalarExtension D C
  let j := TensorProduct.mk ℝ ℂ (↥𝔧) 1
  let g := P.linearExtend j
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro X
    change f (P.linearExtend j X) = X
    rw [ComplexRealForm.linearExtend_apply, map_add, map_smul]
    change f (1 ⊗ₜ[ℝ] P.re X) + Complex.I • f (1 ⊗ₜ[ℝ] P.im X) = X
    simp only [f, normOneMatrixScalarExtension_tmul, one_smul]
    exact P.incl_re_add_I_smul_incl_im X
  have hgf : g.comp f = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    change g (f (z ⊗ₜ[ℝ] X)) = z ⊗ₜ[ℝ] X
    rw [show f (z ⊗ₜ[ℝ] X) = z • P.incl X from normOneMatrixScalarExtension_tmul D C z X,
      map_smul, show g (P.incl X) = (1 : ℂ) ⊗ₜ[ℝ] X from P.linearExtend_incl j X,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact LinearEquiv.ofLinearMap f g hfg hgf

@[simp]
theorem normOneMatrixComplexification_tmul (z : ℂ) (X : 𝔧) :
    normOneMatrixComplexification D C (z ⊗ₜ[ℝ] X) = z • (X : M) :=
  normOneMatrixScalarExtension_tmul D C z X

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ := LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the matrix realization the tangent bracket is the matrix commutator. -/
theorem coe_normOneTangent_lie (X Y : GroupLieAlgebra I₁ G₁) :
    (𝔧).subtype (⁅X, Y⁆ : 𝔤) = ⁅(𝔧).subtype X, (𝔧).subtype Y⁆ := by
  have h := LinearAdjoint.tangent_lie (normOneMatrixRealization D C)
    (contMDiff_normOneMatrixRealization D C) X Y
  rw [tangent_normOneMatrixRealization D C] at h
  exact h

/-- The complexified tangent Lie algebra is the product of general linear Lie algebras. -/
def normOneComplexTangentEquiv : (ℂ ⊗[ℝ] 𝔤) ≃ₗ⁅ℂ⁆ M :=
  { normOneMatrixComplexification D C with
    map_lie' := fun {X Y} => by
      let f : (ℂ ⊗[ℝ] 𝔤) ≃ₗ[ℂ] M := normOneMatrixComplexification D C
      have htmul (z : ℂ) (X : 𝔤) : f (z ⊗ₜ[ℝ] X) = z • (𝔧).subtype X :=
        normOneMatrixComplexification_tmul D C z X
      change f ⁅X, Y⁆ = ⁅f X, f Y⁆
      induction X using TensorProduct.inductionOn with
      | add X X' hX hX' => simp [add_lie, hX, hX']
      | tmul z X =>
        induction Y using TensorProduct.inductionOn with
        | add Y Y' hY hY' =>
          rw [lie_add (z ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] 𝔤) Y Y', map_add, hY, hY', map_add, lie_add]
        | tmul t Y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, htmul, htmul, htmul, smul_lie, lie_smul,
            smul_smul]
          exact congrArg ((z * t) • ·) (coe_normOneTangent_lie D C X Y) }

/-- Tangent conjugation on the full group is matrix conjugation in the model. -/
theorem coe_normOneTangent_conjugation (g : G₁) (X : GroupLieAlgebra I₁ G₁) :
    (𝔧).subtype (groupTangentConjugation I₁ g X) =
      normOneMatrixRealization D C g * (𝔧).subtype X * normOneMatrixRealization D C g⁻¹ := by
  have h := LinearAdjoint.tangent_conjugation (normOneMatrixRealization D C)
    (contMDiff_normOneMatrixRealization D C) g X
  rw [tangent_normOneMatrixRealization D C] at h
  exact h

/-- The complexified adjoint action is conjugation by the matrix tuple. -/
theorem normOneComplexTangentEquiv_conjugation (g : G₁) (X : ℂ ⊗[ℝ] 𝔤) :
    normOneComplexTangentEquiv D C ((groupTangentConjugation I₁ g).toLinearMap.baseChange ℂ X) =
      normOneMatrixRealization D C g * normOneComplexTangentEquiv D C X *
        normOneMatrixRealization D C g⁻¹ := by
  change normOneMatrixComplexification D C
      ((groupTangentConjugation I₁ g).toLinearMap.baseChange ℂ X) =
    normOneMatrixRealization D C g * normOneMatrixComplexification D C X *
      normOneMatrixRealization D C g⁻¹
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp [hX, hY, mul_add, add_mul]
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, normOneMatrixComplexification_tmul,
      normOneMatrixComplexification_tmul, mul_smul_comm, smul_mul_assoc]
    exact congrArg (z • ·) (coe_normOneTangent_conjugation D C g X)

end Langlands.Shimura.KottwitzReal
