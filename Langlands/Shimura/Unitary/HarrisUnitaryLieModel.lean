import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The real matrix Lie algebra of the norm-one group

The exponential Lie model `HarrisUnitaryLieModel n I d` of the closed norm-one group consists of
the tuples of complex matrices `X` with `σ X = -X`, where `σ` is the product of the signature
adjoints (`mem_harrisUnitaryLieModel_iff`). It contains the derivative of every tangent curve
(`IsHarrisUnitaryTangent.mem_lieModel`), every model element is the tangent of its exponential
curve (`isHarrisUnitaryTangent_exp`), and the model is closed under the matrix commutator
(`commutator_mem_harrisUnitaryLieModel`). See `HarrisUnitaryLieModel.md`.
-/

noncomputable section

open NormedSpace
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "σ" => harrisArchimedeanInvolution n I d

/-- The ambient matrix of a point of the norm-one group. -/
abbrev harrisUnitaryMatrix (g : G) : M := g.val.val

@[simp]
theorem harrisUnitaryMatrix_exp (Y : S) :
    harrisUnitaryMatrix (harrisUnitaryExp n I d Y) = exp (Y : M) := rfl

omit [Fintype I] in
/-- The derivative of the ambient matrix of a tangent curve, for the operator norm. -/
theorem IsHarrisUnitaryTangent.hasDerivAt_matrix {γ : ℝ → G} {X : HarrisUnitaryLieAlgebra n I}
    (hγ : IsHarrisUnitaryTangent γ X) :
    HasDerivAt (fun t => harrisUnitaryMatrix (γ t)) X.matrices 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  let e : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : HasDerivAt (fun t => Matrix.of.symm (harrisUnitaryMatrix (γ t) i))
      (Matrix.of.symm (X.matrices i)) 0 :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hγ.2 i a b
  exact e.hasFDerivAt.comp_hasDerivAt 0 he

private theorem skew_of_hasDerivAt {γ : ℝ → G} {Y : M}
    (h0 : γ 0 = 1) (hγ : HasDerivAt (fun t => harrisUnitaryMatrix (γ t)) Y 0) :
    σ Y = -Y := by
  let L : M →L[ℝ] M := (σ).linear.toContinuousLinearMap
  have hσ : HasDerivAt (fun t => σ (harrisUnitaryMatrix (γ t))) (σ Y) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hd := hγ.mul hσ
  have he : (fun t => harrisUnitaryMatrix (γ t)) * (fun t => σ (harrisUnitaryMatrix (γ t))) =
      fun _ => (1 : M) := funext fun t => ((σ).mem_unitary_iff (γ t).val).mp (γ t).property
  have h1 : harrisUnitaryMatrix (1 : G) = 1 := rfl
  have hd' : HasDerivAt (fun _ : ℝ => (1 : M)) (Y + σ Y) 0 := by
    rw [he, h0, h1, (σ).apply_one, mul_one, one_mul] at hd
    exact hd
  have hz := hd'.unique (hasDerivAt_const (0 : ℝ) (1 : M))
  exact eq_neg_of_add_eq_zero_right hz

private theorem signatureAdjoint_exp (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    signatureAdjoint n r (exp X) = exp (signatureAdjoint n r X) := by
  change (signatureUnit n r : Matrix (Fin n) (Fin n) ℂ) * star (exp X) *
      (↑(signatureUnit n r)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
    exp ((signatureUnit n r : Matrix (Fin n) (Fin n) ℂ) * star X *
      (↑(signatureUnit n r)⁻¹ : Matrix (Fin n) (Fin n) ℂ))
  rw [star_exp, Matrix.exp_units_conj]

private theorem sigma_exp (X : M) : σ (exp X) = exp (σ X) := by
  funext i
  let e := Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) i
  have h1 : exp X i = exp (X i) := map_exp e (continuous_apply i) X
  have h2 : exp (σ X) i = exp (σ X i) := map_exp e (continuous_apply i) (σ X)
  change signatureAdjoint n (if i = d then n - 1 else n) (exp X i) = exp (σ X) i
  rw [h1, h2]
  exact signatureAdjoint_exp _ _

/-- The norm-one exponential sends zero to the identity. -/
theorem harrisUnitaryExp_zero : harrisUnitaryExp n I d 0 = 1 :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup n I d)).expG_zero

/-- The exponential Lie model is the skew subspace for the signature adjoint. -/
theorem mem_harrisUnitaryLieModel_iff {X : M} :
    X ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) ↔ σ X = -X := by
  constructor
  · intro hX
    let Y : S := ⟨X, hX⟩
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at he
    have hγ : HasDerivAt
        (fun t : ℝ => harrisUnitaryMatrix (harrisUnitaryExp n I d (t • Y))) X 0 := he
    refine skew_of_hasDerivAt (γ := fun t : ℝ => harrisUnitaryExp n I d (t • Y)) ?_ hγ
    rw [zero_smul]
    exact harrisUnitaryExp_zero
  · intro hX
    apply (mem_lieSubmodule (isClosed_harrisUnitaryGroup n I d)).2
    intro t
    rw [(σ).mem_unitary_iff]
    change exp (t • X) * σ (exp (t • X)) = 1
    rw [sigma_exp, (σ).apply_smul, hX, smul_neg]
    exact (expUnit M (t • X)).val_inv

/-- Tangents along the actual curves lie in the exponential Lie model. -/
theorem IsHarrisUnitaryTangent.mem_lieModel {γ : ℝ → G} {X : HarrisUnitaryLieAlgebra n I}
    (hγ : IsHarrisUnitaryTangent γ X) : X.matrices ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) :=
  mem_harrisUnitaryLieModel_iff.mpr (skew_of_hasDerivAt hγ.1 hγ.hasDerivAt_matrix)

/-- Every model tangent is realized by the corresponding matrix exponential curve. -/
theorem isHarrisUnitaryTangent_exp (Y : S) :
    IsHarrisUnitaryTangent (fun t : ℝ => harrisUnitaryExp n I d (t • Y))
      (HarrisUnitaryLieAlgebra.mk (Y : M)) := by
  refine ⟨?_, fun i a b => ?_⟩
  · change harrisUnitaryExp n I d ((0 : ℝ) • Y) = 1
    rw [zero_smul]
    exact harrisUnitaryExp_zero
  · have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : M) (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at he
    let L : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ LinearMap.proj i)
    exact L.hasFDerivAt.comp_hasDerivAt 0 he

/-- The exponential Lie model is closed under the ambient commutator. -/
theorem commutator_mem_harrisUnitaryLieModel {X Y : M}
    (hX : X ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M))
    (hY : Y ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M)) :
    X * Y - Y * X ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) := by
  rw [mem_harrisUnitaryLieModel_iff] at hX hY ⊢
  rw [(σ).linear.map_sub]
  change σ (X * Y) - σ (Y * X) = -(X * Y - Y * X)
  rw [(σ).apply_mul, (σ).apply_mul, hX, hY, neg_mul_neg, neg_mul_neg, neg_sub]

omit [Fintype I] in
/-- The signature adjoint conjugates complex scalars. -/
theorem harrisUnitaryAdjoint_smul (c : ℂ) (X : M) : σ (c • X) = star c • σ X := by
  funext i
  let J := signatureMatrix n (if i = d then n - 1 else n)
  change J * star (c • X i) * J = star c • (J * star (X i) * J)
  rw [star_smul, Matrix.mul_smul, Matrix.smul_mul]

end Langlands.Shimura
