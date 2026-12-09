import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.Operator
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Invariant derivatives of matrix power sums -/

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] {n : ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℂ

/-- The trace of the product with a fixed matrix, as a complex linear form in one factor. -/
def traceDirection (i : ι) (V : Mₙ) : A →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ V).comp (LinearMap.proj i))

omit [Fintype ι] in
@[simp] theorem traceDirection_apply (i : ι) (V : Mₙ) (X : A) :
    traceDirection i V X = Matrix.trace (V * X i) := rfl

/-- The power-sum function of one factor of the ambient product. -/
def tracePower (i : ι) (k : ℕ) (M : A) : ℂ := Matrix.trace (M i ^ k)

theorem contDiff_tracePower (i : ι) (k : ℕ) :
    ContDiff ℝ ∞ (tracePower (n := n) i k) := by
  let l := ((traceDirection (n := n) i 1).restrictScalars ℝ).toContinuousLinearMap
  have h : tracePower (n := n) i k = l ∘ fun M : A => M ^ k := by
    funext M
    simp [tracePower, l, Pi.pow_apply]
  rw [h]
  exact l.contDiff.comp (contDiff_id.pow k)

theorem leftInvariantDeriv_tracePower_mul (i : ι) (k : ℕ) (X M : A) (V : Mₙ) :
    leftInvariantDeriv X (fun N => Matrix.trace (N i ^ k * V)) M =
      ∑ b ∈ Finset.range k, Matrix.trace (M i ^ (k - b) * X i * M i ^ b * V) := by
  let l : A →L[ℝ] ℂ := ((Matrix.traceLinearMap (Fin n) ℂ ℂ).comp
    ((LinearMap.mulRight ℂ V).comp (LinearMap.proj i))).restrictScalars ℝ |>.toContinuousLinearMap
  unfold leftInvariantDeriv
  have hl (N : A) : l N = Matrix.trace (N i * V) := rfl
  simp_rw [← Pi.pow_apply, ← hl]
  change fderiv ℝ (l ∘ fun N : A => N ^ k) M (M * X) = _
  rw [(l.hasFDerivAt.comp M (hasFDerivAt_pow' k)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  change l (M ^ (k.pred - b) * (M * X) * M ^ b) = _
  simp only [hl, Pi.mul_apply, Pi.pow_apply, ← mul_assoc, ← pow_succ]
  have hbk := Finset.mem_range.mp hb
  rw [show k.pred - b + 1 = k - b by simp only [Nat.pred_eq_sub_one]; omega]

theorem leftInvariantDeriv_tracePower (i : ι) (k : ℕ) (X M : A) :
    leftInvariantDeriv X (tracePower i k) M = (k : ℂ) * traceDirection i (M i ^ k) X := by
  have heq : tracePower i k = fun N : A => Matrix.trace (N i ^ k * (1 : Mₙ)) := by
    funext N
    simp [tracePower]
  rw [heq, leftInvariantDeriv_tracePower_mul, traceDirection_apply]
  simp only [mul_one]
  calc
    _ = ∑ _b ∈ Finset.range k, Matrix.trace (M i ^ k * X i) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hb).le]
    _ = _ := by simp [nsmul_eq_mul]

private theorem sum_trace_mul_single (P Q : Mₙ) :
    ∑ a : Fin n, ∑ b : Fin n,
      Matrix.trace (P * Matrix.single a b 1) * Matrix.trace (Q * Matrix.single b a 1) =
        Matrix.trace (P * Q) := by
  simp_rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_comm (f := fun a b => P b a * Q a b)

private theorem sum_trace_mul_single_mul (P Q : Mₙ) :
    ∑ a : Fin n, ∑ b : Fin n,
      Matrix.trace (P * Matrix.single a b 1 * Q * Matrix.single b a 1) =
        Matrix.trace P * Matrix.trace Q := by
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, P a a * Q b b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc P, mul_assoc P, Matrix.single_mul_mul_single]
      simp [Matrix.trace_mul_single]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm (f := fun a b => P a a * Q b b)

variable [DecidableEq ι] (p : ι → ℕ)

private theorem sum_factorUnit (i : ι) (B : A →ₗ[ℂ] A →ₗ[ℂ] ℂ)
    (hB : ∀ X Y : A, X i = 0 → B X Y = 0) :
    ∑ j : ι × Fin n × Fin n, B (factorUnit j) (factorUnit (j.1, j.2.2, j.2.1)) =
      ∑ a : Fin n, ∑ b : Fin n, B (factorUnit (i, a, b)) (factorUnit (i, b, a)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ z : Fin n × Fin n,
        B (factorUnit (i, z.1, z.2)) (factorUnit (i, z.2, z.1)) := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ _
      exact hB _ _ (Pi.single_eq_of_ne (Ne.symm hj) _)
    _ = _ := Fintype.sum_prod_type _

/-- The contracted product of two matrix trace linear forms. -/
theorem sum_traceDirection_mul (i j : ι) (V W : Mₙ) :
    ∑ d : (ι × Fin n × Fin n) × Bool, squareWeight p d.1 •
        (traceDirection i V (direction p d.1 d.2 : A) *
          traceDirection j W (direction p d.1 d.2 : A)) =
      if i = j then Matrix.trace (V * W) else 0 := by
  let B : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
    ((LinearMap.mul ℂ ℂ).compl₂ (traceDirection j W)).comp (traceDirection i V)
  have hB (X Y : A) : B X Y = traceDirection i V X * traceDirection j W Y := rfl
  simp_rw [← hB, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (∑ d : (ι × Fin n × Fin n) × Bool, (squareWeight p d.1 : ℂ) •
    B (direction p d.1 d.2 : A) (direction p d.1 d.2 : A)) = _
  rw [sum_weighted_pair p B, sum_factorUnit i B (by simp +contextual [hB])]
  by_cases hij : i = j
  · subst j
    simpa [hB, factorUnit] using sum_trace_mul_single V W
  · simp [hij, hB, factorUnit]

private theorem sum_trace_matrixPair (i : ι) (P Q : Mₙ) :
    ∑ d : (ι × Fin n × Fin n) × Bool, squareWeight p d.1 •
        Matrix.trace (P * (direction p d.1 d.2 : A) i * Q * (direction p d.1 d.2 : A) i) =
      Matrix.trace P * Matrix.trace Q := by
  let B : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
    (((LinearMap.mul ℂ Mₙ).compl₂ (LinearMap.proj i)).comp
      ((LinearMap.mulRight ℂ Q).comp ((LinearMap.mulLeft ℂ P).comp (LinearMap.proj i)))).compr₂
        (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hB (X Y : A) : B X Y = Matrix.trace (P * X i * Q * Y i) := rfl
  simp_rw [← hB, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (∑ d : (ι × Fin n × Fin n) × Bool, (squareWeight p d.1 : ℂ) •
    B (direction p d.1 d.2 : A) (direction p d.1 d.2 : A)) = _
  rw [sum_weighted_pair p B, sum_factorUnit i B (by simp +contextual [hB])]
  simpa [hB, factorUnit] using sum_trace_mul_single_mul P Q

/-- The Casimir on a power sum is a polynomial in the power sums of its factor. -/
theorem operator_tracePower (i : ι) (k : ℕ) (M : A) :
    operator p (tracePower i k) M =
      (k : ℂ) * ∑ b ∈ Finset.range k, tracePower i (k - b) M * tracePower i b M := by
  have hDD (X : A) :
      leftInvariantDeriv X (leftInvariantDeriv X (tracePower i k)) M =
        (k : ℂ) * ∑ b ∈ Finset.range k, Matrix.trace (M i ^ (k - b) * X i * M i ^ b * X i) := by
    rw [show leftInvariantDeriv X (tracePower i k) =
      fun N => (k : ℂ) * Matrix.trace (N i ^ k * X i) from
        funext fun N => leftInvariantDeriv_tracePower i k X N]
    have hdiff : DifferentiableAt ℝ (fun N : A => Matrix.trace (N i ^ k * X i)) M := by
      let l : A →L[ℝ] ℂ := ((Matrix.traceLinearMap (Fin n) ℂ ℂ).comp
        ((LinearMap.mulRight ℂ (X i)).comp (LinearMap.proj i))).restrictScalars ℝ
          |>.toContinuousLinearMap
      exact l.differentiableAt.comp M (differentiable_pow k M)
    unfold leftInvariantDeriv
    rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul,
      ← leftInvariantDeriv, leftInvariantDeriv_tracePower_mul]
  simp only [operator, hDD, ← mul_smul_comm, ← Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [sum_trace_matrixPair, tracePower]

local notation "σ" => productUnitaryInvolution ι n p
local notation "G" => productUnitaryGroup ι n p
local notation "val" => unitaryMatrices ι n p

omit [Fintype ι] [DecidableEq ι] in
private theorem trace_adjoint (i : ι) (M : A) :
    Matrix.trace (σ M i) = starRingEnd ℂ (Matrix.trace (M i)) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change signatureAdjoint n (p i) (M i) a a = _
  rw [ComplexMatrix.signatureAdjoint_entry]
  split <;> simp

omit [Fintype ι] [DecidableEq ι] in
private theorem adjoint_pow (M : A) (k : ℕ) : σ (M ^ k) = σ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgebraInvolution.apply_mul, ih, ← pow_succ']

omit [Fintype ι] [DecidableEq ι] in
private theorem adjoint_unitaryMatrices (g : G) : σ (val g) = val g⁻¹ := by
  let a : Aˣ := g
  have ha : (a : A) * σ (a : A) = 1 := (σ).mem_unitary_iff a |>.mp g.property
  have h := congrArg (fun M => (↑a⁻¹ : A) * M) ha
  change σ (a : A) = (↑a⁻¹ : A)
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using h

omit [Fintype ι] [DecidableEq ι] in
/-- The conjugate trace direction on the unitary group is a negative trace direction at the inverse. -/
theorem conj_traceDirection (i : ι) (g : G) (X : unitaryLie ι n p) (k : ℕ) :
    starRingEnd ℂ (traceDirection i (val g i ^ k) (X : A)) =
      -traceDirection i (val g⁻¹ i ^ k) (X : A) := by
  have hX := (mem_unitaryLie_iff (X : A)).mp X.property
  change starRingEnd ℂ (Matrix.trace (((val g) ^ k * (X : A)) i)) =
    -Matrix.trace (val g⁻¹ i ^ k * (X : A) i)
  rw [← trace_adjoint p, AlgebraInvolution.apply_mul, adjoint_pow p, adjoint_unitaryMatrices p, hX]
  simp [Pi.mul_apply, Pi.pow_apply, Matrix.trace_mul_comm ((X : A) i)]

omit [Fintype ι] [DecidableEq ι] in
theorem tracePower_inverse (i : ι) (g : G) (k : ℕ) :
    tracePower i k (val g⁻¹) = starRingEnd ℂ (tracePower i k (val g)) := by
  change Matrix.trace (((val g⁻¹) ^ k) i) = starRingEnd ℂ (Matrix.trace (((val g) ^ k) i))
  rw [← trace_adjoint p, adjoint_pow p, adjoint_unitaryMatrices p]

end Langlands.RealReductive.UnitaryCasimir
