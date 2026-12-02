import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Cyclic trace of a tensor of a positive operator -/

noncomputable section

universe u v

open scoped TensorProduct
open PiTensorProduct

namespace Langlands.Analysis

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Apply the cyclic shift to the tensor positions and then the same operator to
every factor. -/
def cyclicTensorOperator (m : ℕ) (T : Module.End ℂ V) :
    Module.End ℂ (⨂[ℂ] _ : Fin (m + 1), V) :=
  (PiTensorProduct.map fun _ : Fin (m + 1) => T).comp
    (PiTensorProduct.reindex ℂ (fun _ : Fin (m + 1) => V) (finRotate (m + 1)).symm).toLinearMap

private theorem eq_const_of_finRotate {κ : Type v} {m : ℕ}
    (j : Fin (m + 1) → κ) (h : ∀ i, j (finRotate (m + 1) i) = j i) (i : Fin (m + 1)) :
    j i = j 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    have hr : finRotate (m + 1) i.castSucc = i.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))
    exact (congrArg j hr.symm).trans ((h i.castSucc).trans hi)

/-- For an eigenbasis of a finite-dimensional operator, the trace of its cyclic
tensor is the sum of the eigenvalues raised to the length of the cycle. -/
theorem trace_cyclicTensorOperator_eigenbasis {κ : Type v} [Fintype κ]
    (b : Module.Basis κ ℂ V) (T : Module.End ℂ V) (d : κ → ℂ)
    (hT : ∀ i, T (b i) = d i • b i) (m : ℕ) :
    LinearMap.trace ℂ _ (cyclicTensorOperator m T) = ∑ i, d i ^ (m + 1) := by
  classical
  let I := Fin (m + 1)
  let δ (j : I → κ) : Prop := ∀ i, j (finRotate (m + 1) i) = j i
  rw [LinearMap.trace_eq_matrix_trace ℂ (Basis.piTensorProduct fun _ : I => b)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Basis.piTensorProduct_apply, cyclicTensorOperator, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, Equiv.symm_symm, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  have hterm (j : I → κ) :
      (∏ i : I, b.repr (T (b (j (finRotate (m + 1) i)))) (j i)) =
        if δ j then d (j 0) ^ (m + 1) else 0 := by
    by_cases hj : δ j
    · rw [ite_eq_left hj]
      have hp (i : I) : b.repr (T (b (j (finRotate (m + 1) i)))) (j i) = d (j 0) := by
        rw [hj i, hT (j i)]
        simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, eq_const_of_finRotate j hj i]
      simp only [hp, Finset.prod_const, Finset.card_univ, I, Fintype.card_fin]
    · rw [ite_eq_right hj]
      have hbad : ∃ i : I, j (finRotate (m + 1) i) ≠ j i := not_forall.mp hj
      obtain ⟨i, hi⟩ := hbad
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hT]
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hi.symm, smul_zero]
  simp only [hterm]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  let e : {j : I → κ // δ j} ≃ κ :=
    { toFun := fun j => j.1 0
      invFun := fun c => ⟨fun _ => c, fun _ => rfl⟩
      left_inv := fun j => Subtype.ext (funext fun i => (eq_const_of_finRotate j.1 j.2 i).symm)
      right_inv := fun _ => rfl }
  rw [Finset.subtype_univ]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

section Positive

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A nonzero positive operator has nonzero trace on every positive tensor power
after the cyclic shift of the factors. -/
def CyclicPositiveTensorTraceStatement
    (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] : Prop :=
  ∀ (T : Module.End ℂ V) (m : ℕ), T.IsPositive → T ≠ 0 →
    0 < (LinearMap.trace ℂ _ (cyclicTensorOperator m T)).re

theorem cyclicPositiveTensorTrace : CyclicPositiveTensorTraceStatement V := by
  classical
  intro T m hPos hT
  let d := hPos.isSymmetric.eigenvalues rfl
  let b := (hPos.isSymmetric.eigenvectorBasis rfl).toBasis
  have he (i : Fin (Module.finrank ℂ V)) : T (b i) = (d i : ℂ) • b i :=
    hPos.isSymmetric.apply_eigenvectorBasis rfl i
  have hnonneg (i : Fin (Module.finrank ℂ V)) : 0 ≤ d i := hPos.nonneg_eigenvalues rfl i
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! h
    apply hT
    apply b.ext
    intro i
    rw [he i, le_antisymm (h i) (hnonneg i)]
    simp
  rw [trace_cyclicTensorOperator_eigenbasis b T (fun j => (d j : ℂ)) he m]
  change 0 < (Complex.reCLM (∑ j, (d j : ℂ) ^ (m + 1)))
  rw [map_sum]
  simp only [← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re]
  exact Finset.sum_pos' (fun j _ => pow_nonneg (hnonneg j) _) ⟨i, Finset.mem_univ i, pow_pos hi _⟩

end Positive

end Langlands.Analysis
