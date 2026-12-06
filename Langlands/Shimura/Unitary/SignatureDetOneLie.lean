import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Langlands.Shimura.Unitary.SignatureDetOneExponential
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Classical

/-! # The real traceless skew-adjoint Lie algebra and its complexification -/

noncomputable section

open scoped TensorProduct
open NormedSpace

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (r : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "s" => signatureAdjoint n r
local notation "sl" => LieAlgebra.SpecialLinear.sl (Fin n) ℂ

/-- The signature adjoint conjugates the trace. -/
theorem trace_signatureAdjoint (X : M) : (s X).trace = star X.trace := by
  rw [signatureAdjoint_eq, Matrix.trace_mul_comm, ← mul_assoc, signatureMatrix_sq, one_mul,
    Matrix.trace_conjTranspose]

private theorem signatureAdjoint_sub (X Y : M) : s (X - Y) = s X - s Y :=
  map_sub (signatureAdjoint n r).linear X Y

private theorem signatureAdjoint_smul_complex (z : ℂ) (X : M) : s (z • X) = star z • s X := by
  simp only [signatureAdjoint_eq, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The real Lie subalgebra of traceless matrices skew-adjoint for the signature form. -/
def signatureDetOneLie (n r : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | signatureAdjoint n r X = -X ∧ X.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hXt⟩ ⟨hY, hYt⟩
    exact ⟨by rw [AlgebraInvolution.apply_add, hX, hY, neg_add],
      by rw [Matrix.trace_add, hXt, hYt, add_zero]⟩
  smul_mem' := by
    rintro t X ⟨hX, hXt⟩
    exact ⟨by rw [AlgebraInvolution.apply_smul, hX, smul_neg],
      by rw [Matrix.trace_smul, hXt, smul_zero]⟩
  lie_mem' := by
    rintro X Y ⟨hX, _⟩ ⟨hY, _⟩
    refine ⟨?_, LieAlgebra.matrix_trace_commutator_zero _ _ _ _⟩
    change signatureAdjoint n r (X * Y - Y * X) = -(X * Y - Y * X)
    rw [signatureAdjoint_sub, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul,
      hX, hY, neg_mul_neg, neg_mul_neg, neg_sub]

local notation "su" => signatureDetOneLie n r

theorem mem_signatureDetOneLie_iff (X : M) : X ∈ su ↔ s X = -X ∧ X.trace = 0 := Iff.rfl

/-- The inclusion of the real form into the complex traceless matrices. -/
def signatureDetOneLieInclusion : su →ₗ[ℝ] sl where
  toFun X := ⟨X.val, X.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem signatureDetOneLieInclusion_matrix (X : su) :
    (signatureDetOneLieInclusion r X : M) = (X : M) := rfl

private def skewPart (X : sl) : su :=
  ⟨(1 / 2 : ℝ) • (X.val - s X.val), by
    have ht : X.val.trace = 0 := X.property
    refine ⟨?_, ?_⟩
    · rw [AlgebraInvolution.apply_smul, signatureAdjoint_sub, AlgebraInvolution.apply_apply,
        ← smul_neg, neg_sub]
    · rw [Matrix.trace_smul, Matrix.trace_sub, trace_signatureAdjoint, ht, star_zero, sub_self,
        smul_zero]⟩

private theorem skewPart_inclusion (X : su) : skewPart r (signatureDetOneLieInclusion r X) = X := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (X.val - s X.val) = X.val
  rw [X.property.1, sub_neg_eq_add, ← two_smul ℝ X.val, smul_smul]
  norm_num

private theorem skewPart_I_inclusion (X : su) :
    skewPart r (Complex.I • signatureDetOneLieInclusion r X) = 0 := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (Complex.I • X.val - s (Complex.I • X.val)) = 0
  rw [signatureAdjoint_smul_complex, show star Complex.I = -Complex.I from Complex.conj_I,
    X.property.1, smul_neg, neg_smul, neg_neg, sub_self, smul_zero]

private theorem skewPart_add (X Y : sl) : skewPart r (X + Y) = skewPart r X + skewPart r Y := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (X.val + Y.val - s (X.val + Y.val)) =
    (1 / 2 : ℝ) • (X.val - s X.val) + (1 / 2 : ℝ) • (Y.val - s Y.val)
  rw [AlgebraInvolution.apply_add, ← smul_add]
  congr 1
  abel

/-- Every traceless complex matrix decomposes into a real skew-adjoint part and
`I` times another real skew-adjoint part. -/
theorem exists_signatureDetOneLie_complexDirections (X : sl) :
    ∃ Y Z : su, signatureDetOneLieInclusion r Y + Complex.I • signatureDetOneLieInclusion r Z = X := by
  refine ⟨skewPart r X, -skewPart r (Complex.I • X), ?_⟩
  apply Subtype.ext
  let A := X.val
  change (1 / 2 : ℝ) • (A - s A) +
    Complex.I • -((1 / 2 : ℝ) • (Complex.I • A - s (Complex.I • A))) = A
  have hhalf (B : M) : (1 / 2 : ℝ) • B = (1 / 2 : ℂ) • B := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    norm_num
  rw [signatureAdjoint_smul_complex, show star Complex.I = -Complex.I from Complex.conj_I,
    neg_smul, sub_neg_eq_add, ← smul_add, hhalf, hhalf, smul_neg, ← neg_smul, smul_smul, smul_smul]
  have hscalar : (-Complex.I) * (1 / 2 : ℂ) * Complex.I = 1 / 2 := by
    rw [mul_assoc, mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  rw [hscalar]
  module

private def complexificationLinear : ℂ ⊗[ℝ] su →ₗ[ℂ] sl :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.id.smulRight (signatureDetOneLieInclusion r))

@[simp] private theorem complexificationLinear_tmul (z : ℂ) (X : su) :
    complexificationLinear r (z ⊗ₜ[ℝ] X) = z • signatureDetOneLieInclusion r X := rfl

private def complexificationHom : ℂ ⊗[ℝ] su →ₗ⁅ℂ⁆ sl where
  __ := complexificationLinear r
  map_lie' {x y} := by
    change complexificationLinear r ⁅x, y⁆ = ⁅complexificationLinear r x, complexificationLinear r y⁆
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      induction y using TensorProduct.inductionOn with
      | tmul w Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, complexificationLinear_tmul,
          complexificationLinear_tmul, complexificationLinear_tmul, smul_lie, lie_smul, smul_smul]
        rfl
      | add u v hu hv => simp only [LieRing.lie_add, map_add, hu, hv]
    | add u v hu hv => simp only [LieRing.add_lie, map_add, hu, hv]

private theorem exists_tensorDirections (x : ℂ ⊗[ℝ] su) :
    ∃ Y Z : su, x = (1 : ℂ) ⊗ₜ[ℝ] Y + Complex.I ⊗ₜ[ℝ] Z := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    refine ⟨z.re • X, z.im • X, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    change z = (z.re : ℂ) * 1 + (z.im : ℂ) * Complex.I
    simpa only [mul_one] using (Complex.re_add_im z).symm
  | add x y hx hy =>
    obtain ⟨X₁, Y₁, rfl⟩ := hx
    obtain ⟨X₂, Y₂, rfl⟩ := hy
    refine ⟨X₁ + X₂, Y₁ + Y₂, ?_⟩
    simp only [TensorProduct.tmul_add]
    abel

private theorem complexificationLinear_injective :
    Function.Injective (complexificationLinear (n := n) r) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨Y, Z, rfl⟩ := exists_tensorDirections r x
  rw [map_add, complexificationLinear_tmul, complexificationLinear_tmul, one_smul] at hx
  have hzero : skewPart r (0 : sl) = 0 := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((0 : M) - s 0) = 0
    simp
  have hY : Y = 0 := by
    simpa only [skewPart_add, skewPart_inclusion, skewPart_I_inclusion, add_zero, hzero] using
      congrArg (skewPart r) hx
  have hZ : Z = 0 := by
    rw [hY, map_zero, zero_add] at hx
    exact Subtype.ext (congrArg (fun A : sl => A.val)
      ((smul_eq_zero.mp hx).resolve_left Complex.I_ne_zero))
  simp [hY, hZ]

/-- The complexification of the real traceless signature Lie algebra is
the complex special linear Lie algebra, by extending matrix inclusion. -/
def signatureDetOneLieComplexification : ℂ ⊗[ℝ] su ≃ₗ⁅ℂ⁆ sl :=
  LieEquiv.ofBijective (complexificationHom r) ⟨complexificationLinear_injective r, by
    intro X
    obtain ⟨Y, Z, h⟩ := exists_signatureDetOneLie_complexDirections r X
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] Y + Complex.I ⊗ₜ[ℝ] Z, ?_⟩
    change complexificationLinear r _ = _
    simpa only [map_add, complexificationLinear_tmul, one_smul] using h⟩

@[simp] theorem signatureDetOneLieComplexification_tmul (z : ℂ) (X : su) :
    (signatureDetOneLieComplexification r (z ⊗ₜ[ℝ] X) : M) = z • X.val := rfl

/-- The exponential curve in the determinant-one unitary group with direction `X`. -/
def signatureDetOneLieCurve (X : su) (t : ℝ) : signatureDetOne n r :=
  signatureDetOneExp r (t • X).val (t • X).property.1 (t • X).property.2

section Exponential

open scoped Matrix.Norms.L2Operator

local instance signatureDetOneLieNormedAlgebraRat : NormedAlgebra ℚ M :=
  NormedAlgebra.restrictScalars ℚ ℂ M
local instance signatureDetOneLieNormedAlgebraReal : NormedAlgebra ℝ M :=
  NormedAlgebra.restrictScalars ℝ ℂ M

@[simp] theorem signatureDetOneLieCurve_matrix (X : su) (t : ℝ) :
    (signatureDetOneLieCurve r X t).val.val.val = exp (t • X.val) :=
  signatureDetOneExp_matrix r _ _ _

theorem hasDerivAt_signatureDetOneLieCurve_matrix (X : su) :
    HasDerivAt (fun t => (signatureDetOneLieCurve r X t).val.val.val) X.val 0 := by
  simpa only [signatureDetOneLieCurve_matrix, zero_smul, exp_zero, one_mul] using
    hasDerivAt_exp_smul_const X.val (0 : ℝ)

end Exponential

end Langlands.Shimura
