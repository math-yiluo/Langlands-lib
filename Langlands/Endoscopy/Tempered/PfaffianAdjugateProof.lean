import Langlands.Endoscopy.Tempered.PfaffianAdjugateStatement
import Langlands.Endoscopy.Tempered.PfaffianSumProof
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Differentiating congruences in matrix unit directions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise
namespace PfaffianAdjugate

variable {F ι : Type*} [NontriviallyNormedField F] [Fintype ι] [DecidableEq ι]

private theorem det_single (i j : ι) (t : F) :
    (1 + t • single j i (1 : F)).det = 1 + t * (1 : Matrix ι ι F) i j := by
  have he : t • single j i (1 : F) =
      replicateCol Unit (Pi.single j t) * replicateRow Unit (Pi.single i (1 : F)) := by
    ext a b
    by_cases ha : j = a <;> by_cases hb : i = b <;>
      simp [mul_apply, single, ha, hb, eq_comm]
  rw [he, det_one_add_replicateCol_mul_replicateRow, single_dotProduct, one_mul]
  simp [Pi.single_apply, Matrix.one_apply]

private theorem variation (A E : Matrix ι ι F) :
    HasDerivAt (fun t : F => (1 + t • E)ᵀ * A * (1 + t • E)) (Eᵀ * A + A * E) 0 := by
  have hex (t : F) : (1 + t • E)ᵀ * A * (1 + t • E) =
      A + t • (Eᵀ * A + A * E) + (t * t) • (Eᵀ * A * E) := by
    simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    abel
  rw [funext hex]
  have ht := hasDerivAt_id' (0 : F)
  have h := (((ht.smul_const (Eᵀ * A + A * E)).const_add A).add
    ((ht.mul ht).smul_const (Eᵀ * A * E)))
  simp only [mul_zero, zero_mul, add_zero, zero_smul, one_smul] at h
  exact h

omit [DecidableEq ι] in
private theorem tr_var (A H E : Matrix ι ι F) (ha : Aᵀ = -A) (hh : Hᵀ = -H) :
    trace (H * (Eᵀ * A + A * E)) = 2 * trace (H * A * E) := by
  have ht : trace (H * (Eᵀ * A)) = trace (H * A * E) := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, ha, hh,
      Matrix.neg_mul, neg_mul_neg, trace_mul_cycle]
  rw [Matrix.mul_add, trace_add, ht, ← Matrix.mul_assoc, two_mul]

end PfaffianAdjugate
open PfaffianAdjugate

theorem pfaffianAdjugate : PfaffianAdjugateStatement := by
  intro F _ _ ι _ _ J _ e A H l ha hh hd hl
  have h : H * A = (pfaffianSum e A / 2) • (1 : Matrix ι ι F) := by
    ext i j
    let E := single j i (1 : F)
    have hv : HasFDerivAt (pfaffianSum e) l ((1 + (0 : F) • E)ᵀ * A * (1 + (0 : F) • E)) := by
      simpa using hd
    have h₁ := hv.comp_hasDerivAt 0 (variation A E)
    have he : pfaffianSum e ∘ (fun t : F => (1 + t • E)ᵀ * A * (1 + t • E)) =
        fun t => (1 + t * (1 : Matrix ι ι F) i j) * pfaffianSum e A := by
      funext t
      rw [Function.comp_apply, (pfaffianSum_laws e A).1, det_single]
    rw [he] at h₁
    have h₂ := (((hasDerivAt_id' (0 : F)).mul_const ((1 : Matrix ι ι F) i j)).const_add 1).mul_const
      (pfaffianSum e A)
    have h₃ : l (Eᵀ * A + A * E) = 1 * (1 : Matrix ι ι F) i j * pfaffianSum e A :=
      h₁.unique h₂
    rw [hl (Eᵀ * A + A * E) (by simp [transpose_mul, ha, add_comm]), tr_var A H E ha hh] at h₃
    simp only [E, trace_mul_single, MulOpposite.op_one, one_smul, one_mul] at h₃
    rw [Matrix.smul_apply, smul_eq_mul]
    linear_combination h₃ / 2
  refine ⟨h, ?_⟩
  have ht := congrArg Matrix.transpose h
  rwa [transpose_mul, ha, hh, neg_mul_neg, transpose_smul, transpose_one] at ht

end Langlands.Endoscopy.Tempered
