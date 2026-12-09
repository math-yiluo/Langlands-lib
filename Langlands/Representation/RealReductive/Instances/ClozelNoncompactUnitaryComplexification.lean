import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryStructure
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm

/-! # The complexified Lie algebra of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

/-- The group `⁰G` of `U(n - 1, 1)` with its structure `zeroReductive`. -/
abbrev clozelNoncompactZero (n : ℕ) :
    RealReductiveGroup (𝕄 n) (clozelNoncompactUnitary n).zeroGroup :=
  (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)

variable {n : ℕ}

/-- The involution of `U(n - 1, 1)` is `X ↦ J X^* J` with `J = signatureMatrix n (n - 1)`. -/
theorem noncompactInvolution_apply (X : 𝕄 n) :
    ClozelRealPlace.noncompactInvolution n X () =
      signatureMatrix n (n - 1) * (X ())ᴴ * signatureMatrix n (n - 1) :=
  rfl

/-- The involution is conjugate-linear over `ℂ`. -/
theorem noncompactInvolution_smul (z : ℂ) (X : 𝕄 n) :
    ClozelRealPlace.noncompactInvolution n (z • X) =
      star z • ClozelRealPlace.noncompactInvolution n X := by
  funext u
  cases u
  simp [noncompactInvolution_apply, Matrix.conjTranspose_smul]

/-- The Lie algebra of `⁰G` is the real form `{X | X + σ X = 0}`. -/
theorem mem_clozelNoncompactZero_lieAlgebra {X : 𝕄 n} :
    X ∈ (clozelNoncompactZero n).lieAlgebra ↔
      X + ClozelRealPlace.noncompactInvolution n X = 0 := by
  rw [RealReductiveGroup.zeroReductive_lieAlgebra_eq _ _ (clozelNoncompactUnitary_zeroGroup n)]
  exact mem_clozelNoncompactUnitary_lieAlgebra

/-- For `X` in the Lie algebra, `σ X = -X`. -/
theorem noncompactInvolution_of_mem {X : 𝕄 n} (hX : X ∈ (clozelNoncompactZero n).lieAlgebra) :
    ClozelRealPlace.noncompactInvolution n X = -X :=
  eq_neg_of_add_eq_zero_right (mem_clozelNoncompactZero_lieAlgebra.mp hX)

variable (n)

/-- The component `(Y - σ Y) / 2` of `Y` in the Lie algebra. -/
def clozelLieRe : 𝕄 n →ₗ[ℝ] (clozelNoncompactZero n).lieAlgebra where
  toFun Y := ⟨(2⁻¹ : ℝ) • (Y - ClozelRealPlace.noncompactInvolution n Y), by
    rw [mem_clozelNoncompactZero_lieAlgebra, AlgebraInvolution.apply_smul,
      (ClozelRealPlace.noncompactInvolution n).linear.map_sub]
    change (2⁻¹ : ℝ) • (Y - ClozelRealPlace.noncompactInvolution n Y) +
      (2⁻¹ : ℝ) • (ClozelRealPlace.noncompactInvolution n Y -
        ClozelRealPlace.noncompactInvolution n (ClozelRealPlace.noncompactInvolution n Y)) = 0
    rw [AlgebraInvolution.apply_apply, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]⟩
  map_add' Y Z := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • (Y + Z - ClozelRealPlace.noncompactInvolution n (Y + Z)) =
      (2⁻¹ : ℝ) • (Y - ClozelRealPlace.noncompactInvolution n Y) +
        (2⁻¹ : ℝ) • (Z - ClozelRealPlace.noncompactInvolution n Z)
    rw [AlgebraInvolution.apply_add, ← smul_add]
    congr 1
    abel
  map_smul' r Y := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • (r • Y - ClozelRealPlace.noncompactInvolution n (r • Y)) =
      r • ((2⁻¹ : ℝ) • (Y - ClozelRealPlace.noncompactInvolution n Y))
    rw [AlgebraInvolution.apply_smul, ← smul_sub, smul_comm]

/-- The component `-i (Y + σ Y) / 2` of `Y`, so that `Y = (Y - σ Y) / 2 + i (-i (Y + σ Y) / 2)`. -/
def clozelLieIm : 𝕄 n →ₗ[ℝ] (clozelNoncompactZero n).lieAlgebra where
  toFun Y := ⟨(-Complex.I / 2) • (Y + ClozelRealPlace.noncompactInvolution n Y), by
    rw [mem_clozelNoncompactZero_lieAlgebra, noncompactInvolution_smul, AlgebraInvolution.apply_add,
      AlgebraInvolution.apply_apply, add_comm (ClozelRealPlace.noncompactInvolution n Y) Y,
      ← add_smul]
    have : -Complex.I / 2 + star (-Complex.I / 2) = 0 := by
      apply Complex.ext <;> simp
      ring
    rw [this, zero_smul]⟩
  map_add' Y Z := by
    apply Subtype.ext
    change (-Complex.I / 2) • (Y + Z + ClozelRealPlace.noncompactInvolution n (Y + Z)) =
      (-Complex.I / 2) • (Y + ClozelRealPlace.noncompactInvolution n Y) +
        (-Complex.I / 2) • (Z + ClozelRealPlace.noncompactInvolution n Z)
    rw [AlgebraInvolution.apply_add, ← smul_add]
    congr 1
    abel
  map_smul' r Y := by
    apply Subtype.ext
    change (-Complex.I / 2) • (r • Y + ClozelRealPlace.noncompactInvolution n (r • Y)) =
      r • ((-Complex.I / 2) • (Y + ClozelRealPlace.noncompactInvolution n Y))
    rw [AlgebraInvolution.apply_smul, ← smul_add, smul_comm]

/-- The complex-linear map `ℂ ⊗_ℝ 𝔤 → Unit → M_n(ℂ)`, `z ⊗ X ↦ z X`. -/
def clozelComplexMap : (clozelNoncompactZero n).complexLieAlgebra →ₗ[ℂ] 𝕄 n :=
  ((clozelNoncompactZero n).lieAlgebra.incl : (clozelNoncompactZero n).lieAlgebra →ₗ[ℝ] 𝕄 n
    ).liftBaseChange ℂ

@[simp] theorem clozelComplexMap_tmul (z : ℂ) (X : (clozelNoncompactZero n).lieAlgebra) :
    clozelComplexMap n (z ⊗ₜ[ℝ] X) = z • (X : 𝕄 n) :=
  rfl

/-- The inverse of `clozelComplexMap`. -/
def clozelComplexInv (Y : 𝕄 n) : (clozelNoncompactZero n).complexLieAlgebra :=
  (1 : ℂ) ⊗ₜ[ℝ] clozelLieRe n Y + Complex.I ⊗ₜ[ℝ] clozelLieIm n Y

theorem clozelComplexInv_add (Y Z : 𝕄 n) :
    clozelComplexInv n (Y + Z) = clozelComplexInv n Y + clozelComplexInv n Z := by
  simp only [clozelComplexInv, map_add, TensorProduct.tmul_add]
  abel

theorem clozelLieRe_smul (z : ℂ) (X : (clozelNoncompactZero n).lieAlgebra) :
    clozelLieRe n (z • (X : 𝕄 n)) = z.re • X := by
  apply Subtype.ext
  change (2⁻¹ : ℝ) • (z • (X : 𝕄 n) - ClozelRealPlace.noncompactInvolution n (z • (X : 𝕄 n))) =
    z.re • (X : 𝕄 n)
  rw [noncompactInvolution_smul, noncompactInvolution_of_mem X.2, smul_neg, sub_neg_eq_add,
    ← add_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp
  ring

theorem clozelLieIm_smul (z : ℂ) (X : (clozelNoncompactZero n).lieAlgebra) :
    clozelLieIm n (z • (X : 𝕄 n)) = z.im • X := by
  apply Subtype.ext
  change (-Complex.I / 2) •
      (z • (X : 𝕄 n) + ClozelRealPlace.noncompactInvolution n (z • (X : 𝕄 n))) =
    z.im • (X : 𝕄 n)
  rw [noncompactInvolution_smul, noncompactInvolution_of_mem X.2, smul_neg, ← sub_eq_add_neg,
    ← sub_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp
  ring

theorem clozelComplexInv_map (x : (clozelNoncompactZero n).complexLieAlgebra) :
    clozelComplexInv n (clozelComplexMap n x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [clozelComplexMap_tmul, clozelComplexInv, clozelLieRe_smul, clozelLieIm_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add x y hx hy =>
    rw [map_add, clozelComplexInv_add, hx, hy]

theorem clozelComplexMap_inv (Y : 𝕄 n) : clozelComplexMap n (clozelComplexInv n Y) = Y := by
  rw [clozelComplexInv, map_add, clozelComplexMap_tmul, clozelComplexMap_tmul, one_smul]
  change (2⁻¹ : ℝ) • (Y - ClozelRealPlace.noncompactInvolution n Y) +
    Complex.I • ((-Complex.I / 2) • (Y + ClozelRealPlace.noncompactInvolution n Y)) = Y
  rw [smul_smul, ← Complex.coe_smul]
  have : Complex.I * (-Complex.I / 2) = ((2⁻¹ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [this, ← smul_add, sub_add_add_cancel, ← two_smul ℂ Y, smul_smul,
    show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]

theorem clozelComplexMap_lie (x y : (clozelNoncompactZero n).complexLieAlgebra) :
    clozelComplexMap n ⁅x, y⁆ = ⁅clozelComplexMap n x, clozelComplexMap n y⁆ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    erw [add_lie]
    rw [map_add, h₁, h₂, map_add, add_lie]
  | tmul z X =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      erw [lie_add (show (clozelNoncompactZero n).complexLieAlgebra from z ⊗ₜ[ℝ] X) y₁ y₂]
      rw [map_add, h₁, h₂, map_add, lie_add]
    | tmul w Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, clozelComplexMap_tmul, clozelComplexMap_tmul,
        clozelComplexMap_tmul, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, smul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        smul_smul, mul_comm w z]

/-- **The complexification of the Lie algebra of `U(n - 1, 1)`**: `z ⊗ X ↦ z X` is an
isomorphism of complex Lie algebras `ℂ ⊗_ℝ 𝔲(n - 1, 1) ≅ Unit → M_n(ℂ)`. -/
def clozelComplexLieEquiv : (clozelNoncompactZero n).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝕄 n :=
  { clozelComplexMap n with
    invFun := clozelComplexInv n
    left_inv := clozelComplexInv_map n
    right_inv := clozelComplexMap_inv n
    map_lie' := fun {x y} => clozelComplexMap_lie n x y }

@[simp] theorem clozelComplexLieEquiv_tmul (z : ℂ) (X : (clozelNoncompactZero n).lieAlgebra) :
    clozelComplexLieEquiv n (z ⊗ₜ[ℝ] X) = z • (X : 𝕄 n) :=
  rfl

end Langlands.RealReductive
