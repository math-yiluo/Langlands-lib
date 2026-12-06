import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Langlands.Shimura.Unitary.ComplexGroupNaturality
import Langlands.Shimura.Unitary.HarrisArchimedeanPair

/-! # The complexified Harris Lie algebra in matrix coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisSignatureCharts

open NumberField AlgebraInvolution _root_.Algebra
open scoped TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {σ : SecondKindInvolution E F A} {n : ℕ} {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts σ n Φ) {ι : Type a} [Fintype ι] (b : Module.Basis ι E A)

local notation "I" => (E →+* ℝ)
local notation "G" => σ.rationalInvolution
local notation "B" => (ℂ ⊗[ℚ] A)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "𝔤" => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange G ℂ)

private def harrisLieCoordinates (hA : Function.Injective (algebraMap ℂ B)) :
    𝔤 →ₗ⁅ℂ⁆ HarrisLieAlgebra n I where
  toFun X := HarrisLieAlgebra.mk (((G).baseChange ℂ).lieMultiplier hA X)
    (fun j => (C.scalarMatrixEquiv b ℂ X.val j).1)
  map_add' X Y := by
    apply HarrisLieAlgebra.ext
    · exact map_add (((G).baseChange ℂ).lieMultiplier hA) X Y
    · funext j
      change (C.scalarMatrixEquiv b ℂ (X.val + Y.val) j).1 = _
      rw [map_add]
      rfl
  map_smul' c X := by
    apply HarrisLieAlgebra.ext
    · exact map_smul (((G).baseChange ℂ).lieMultiplier hA) c X
    · funext j
      change (C.scalarMatrixEquiv b ℂ (c • X.val) j).1 = _
      rw [map_smul]
      rfl
  map_lie' {X Y} := by
    apply HarrisLieAlgebra.ext
    · let c := ((G).baseChange ℂ).lieMultiplier hA
      change c ⁅X, Y⁆ = c X * c Y - c Y * c X
      rw [((G).baseChange ℂ).lieMultiplier_lie hA X Y, mul_comm (c X) (c Y), sub_self]
    · funext j
      change (C.scalarMatrixEquiv b ℂ (X.val * Y.val - Y.val * X.val) j).1 = _
      rw [map_sub, _root_.map_mul, _root_.map_mul]
      rfl

private theorem harrisLieCoordinates_second (hA : Function.Injective (algebraMap ℂ B))
    (X : 𝔤) (j : I) :
    (C.scalarMatrixEquiv b ℂ X.val j).2 =
      algebraMap ℂ M (harrisLieCoordinates C b hA X).factor -
        ComplexMatrix.signatureTransposeOver ℂ n (if j = C.distinguished then n - 1 else n)
          ((harrisLieCoordinates C b hA X).matrices j) := by
  have h := congrArg (fun x : B => (C.scalarMatrixEquiv b ℂ x j).2)
    (((G).baseChange ℂ).add_apply_eq_lieMultiplier hA X)
  simp only [map_add, C.scalarMatrixEquiv_involution ℂ b, AlgEquiv.commutes] at h
  have h' : (C.scalarMatrixEquiv b ℂ X.val j).2 +
      ComplexMatrix.signatureTransposeOver ℂ n (if j = C.distinguished then n - 1 else n)
        (C.scalarMatrixEquiv b ℂ X.val j).1 =
      algebraMap ℂ M (((G).baseChange ℂ).lieMultiplier hA X) := by
    change (C.scalarMatrixEquiv b ℂ X.val j).2 +
      (ComplexMatrix.scalarSignatureInvolution ℂ n (if j = C.distinguished then n - 1 else n)
        (C.scalarMatrixEquiv b ℂ X.val j)).2 =
      algebraMap ℂ M (((G).baseChange ℂ).lieMultiplier hA X) at h
    simpa only [ComplexMatrix.scalarSignatureInvolution_apply] using h
  exact eq_sub_of_add_eq h'

/-- The actual complexified similitude Lie algebra is the Harris Lie algebra. The coordinates
are the multiplier differential and the first matrix of each signature pair. -/
def harrisComplexLieEquiv (hA : Function.Injective (algebraMap ℂ B)) :
    𝔤 ≃ₗ⁅ℂ⁆ HarrisLieAlgebra n I := by
  apply LieEquiv.ofBijective (harrisLieCoordinates C b hA)
  constructor
  · intro X Y h
    apply Subtype.ext
    apply (C.scalarMatrixEquiv b ℂ).injective
    funext j
    apply Prod.ext
    · exact congrArg (fun x : HarrisLieAlgebra n I => x.matrices j) h
    · rw [harrisLieCoordinates_second C b hA, harrisLieCoordinates_second C b hA, h]
  · intro x
    let θ (j : I) := ComplexMatrix.signatureTransposeInvolution ℂ n
      (if j = C.distinguished then n - 1 else n)
    let P (j : I) : M × M := (x.matrices j, algebraMap ℂ M x.factor - θ j (x.matrices j))
    let X := (C.scalarMatrixEquiv b ℂ).symm P
    have hb : C.scalarMatrixEquiv b ℂ X = P := (C.scalarMatrixEquiv b ℂ).apply_symm_apply _
    have he : X + (G).baseChange ℂ X = algebraMap ℂ B x.factor := by
      apply (C.scalarMatrixEquiv b ℂ).injective
      rw [map_add, C.scalarMatrixEquiv_involution ℂ b, hb, AlgEquiv.commutes]
      funext j
      have hs : θ j (algebraMap ℂ M x.factor) = algebraMap ℂ M x.factor := by
        simp only [Algebra.algebraMap_eq_smul_one, (θ j).apply_smul, (θ j).apply_one]
      change P j + ComplexMatrix.scalarSignatureInvolution ℂ n _ (P j) = _
      rw [ComplexMatrix.scalarSignatureInvolution_apply]
      change (x.matrices j + θ j (algebraMap ℂ M x.factor - θ j (x.matrices j)),
        (algebraMap ℂ M x.factor - θ j (x.matrices j)) + θ j (x.matrices j)) =
        (algebraMap ℂ M x.factor, algebraMap ℂ M x.factor)
      rw [(θ j).apply_sub', (θ j).apply_apply, hs]
      exact Prod.ext (by abel_nf) (by abel_nf)
    let Y : 𝔤 := ⟨X, ⟨x.factor, he⟩⟩
    refine ⟨Y, HarrisLieAlgebra.ext (((G).baseChange ℂ).lieMultiplier_eq hA Y he) ?_⟩
    funext j
    change (C.scalarMatrixEquiv b ℂ X j).1 = x.matrices j
    rw [hb]

@[simp] theorem harrisComplexLieEquiv_factor (hA : Function.Injective (algebraMap ℂ B)) (X : 𝔤) :
    (C.harrisComplexLieEquiv b hA X).factor = ((G).baseChange ℂ).lieMultiplier hA X := rfl

@[simp] theorem harrisComplexLieEquiv_matrices (hA : Function.Injective (algebraMap ℂ B))
    (X : 𝔤) (j : I) : (C.harrisComplexLieEquiv b hA X).matrices j =
      (C.scalarMatrixEquiv b ℂ X.val j).1 := rfl

/-- The first matrix of a real tensor after complex scalar extension is the
matrix of the original real chart. -/
theorem scalarMatrixEquiv_changeCoefficients_real (z : ℝ ⊗[ℚ] A) (j : I) :
    (C.scalarMatrixEquiv b ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) z) j).1 =
      C.realMatrixEquiv b z j := by
  have he : C.scalarMatrixEquiv b ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) z) =
      C.iteratedScalarMatrixEquiv b ℂ ((1 : ℂ) ⊗ₜ[ℝ] z) := by
    change C.iteratedScalarMatrixEquiv b ℂ
      (baseChangeTowerEquiv ℚ ℝ ℂ A (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) z)) = _
    apply congrArg (C.iteratedScalarMatrixEquiv b ℂ)
    apply (baseChangeTowerEquiv ℚ ℝ ℂ A).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    induction z using TensorProduct.inductionOn with
    | tmul r a =>
      rw [changeCoefficients_tmul, baseChangeTowerEquiv_symm_tmul]
      change (r : ℂ) ⊗ₜ[ℚ] a = (r • (1 : ℂ)) ⊗ₜ[ℚ] a
      rw [Algebra.smul_def, mul_one]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  rw [he, C.iteratedScalarMatrixEquiv_tmul]
  simp

/-- In the split complex product, the embedded real point has its actual Harris matrices and
its real multiplier included in the complex units. -/
theorem scalarGroupSplitting_realPoint (g : HarrisRealGroup n I C.distinguished) :
    C.scalarGroupSplitting b ℂ
      ((G).pointsMap (Complex.ofRealAm.restrictScalars ℚ) ((C.realSimilitudesEquiv b).symm g)) =
      (MulEquiv.piUnits g.val.1, Units.map Complex.ofRealHom.toMonoidHom g.val.2) := by
  let u := ((C.realSimilitudesEquiv b).symm g).val.1
  have hu : C.realMatrixEquiv b u = (g.val.1 : I → M) := by
    have h := (C.realSimilitudesEquiv b).apply_symm_apply g
    exact congrArg (fun q : HarrisRealGroup n I C.distinguished => (q.val.1 : I → M)) h
  apply Prod.ext
  · funext j
    apply Units.ext
    change (C.scalarMatrixEquiv b ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ)
      (u : ℝ ⊗[ℚ] A)) j).1 = (g.val.1 : I → M) j
    rw [← hu]
    exact scalarMatrixEquiv_changeCoefficients_real C b _ j
  · apply Units.ext
    rfl

/-- The first matrix of a dual-number tangent point in the complex product chart. -/
theorem scalarGroupSplitting_tangentPoint_matrix (X : B) (c : ℂ)
    (hX : X + (G).baseChange ℂ X = algebraMap ℂ B c) (j : I) :
    ((C.scalarGroupSplitting b (DualRing ℂ) ((G).tangentPoint X c hX)).1 j :
      Matrix (Fin n) (Fin n) (DualRing ℂ)) =
      1 + (DualRing.eps : DualRing ℂ) • ((C.scalarMatrixEquiv b ℂ X j).1.map
        (algebraMap ℂ (DualRing ℂ))) := by
  let e := C.scalarMatrixEquiv b (DualRing ℂ)
  let f := Algebra.ofId ℂ (DualRing ℂ)
  have hf : e (dualInclusion (R := ℚ) X) =
      fun τ => ((C.scalarMatrixEquiv b ℂ X τ).1.map f, (C.scalarMatrixEquiv b ℂ X τ).2.map f) :=
    C.scalarMatrixEquiv_natural b f X
  change (e (1 + (DualRing.eps : DualRing ℂ) • dualInclusion X) j).1 = _
  rw [map_add, _root_.map_one, map_smul, hf]
  rfl

/-- The multiplier of a dual-number tangent point in the complex product chart. -/
theorem scalarGroupSplitting_tangentPoint_multiplier (X : B) (c : ℂ)
    (hX : X + (G).baseChange ℂ X = algebraMap ℂ B c) :
    ((C.scalarGroupSplitting b (DualRing ℂ) ((G).tangentPoint X c hX)).2 : DualRing ℂ) =
      1 + c • DualRing.eps := rfl

end Langlands.Shimura.HarrisSignatureCharts
