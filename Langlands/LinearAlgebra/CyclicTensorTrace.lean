import Langlands.LinearAlgebra.FiniteRankTensorTrace
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Trace of a tensor endomorphism composed with a cyclic shift -/

namespace Langlands

open scoped TensorProduct

universe uK uV

private theorem matrix_list_prod_apply {k I : Type*} [CommSemiring k] [Fintype I] [DecidableEq I]
    {m : ℕ} (T : Fin (m + 1) → Matrix I I k) (i j : I) :
    ((List.ofFn T).prod) i j =
      ∑ p : Fin m → I, ∏ a : Fin (m + 1),
        T a (Fin.cons (α := fun _ => I) i p a) (Fin.snoc (α := fun _ => I) p j a) := by
  classical
  induction m generalizing i j with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc_zero]
  | succ m ih =>
    have hprod : (List.ofFn T).prod = T 0 * (List.ofFn (Fin.tail T)).prod := by
      simp only [Fin.tail_def, List.ofFn_succ, List.prod_cons]
    let e : (I × (Fin m → I)) ≃ (Fin (m + 1) → I) := Fin.consEquiv fun _ => I
    calc
      ((List.ofFn T).prod) i j =
          ∑ t : I, ∑ p : Fin m → I, T 0 i t *
            ∏ a : Fin (m + 1),
              Fin.tail T a (Fin.cons (α := fun _ => I) t p a) (Fin.snoc (α := fun _ => I) p j a) := by
        rw [hprod, Matrix.mul_apply]
        simp_rw [ih, Finset.mul_sum]
      _ = ∑ p : Fin (m + 1) → I, ∏ a : Fin (m + 2),
          T a (Fin.cons (α := fun _ => I) i p a) (Fin.snoc (α := fun _ => I) p j a) := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro p _
        change _ = ∏ a,
          T a (Fin.cons (α := fun _ => I) i (Fin.cons t p) a)
            (Fin.snoc (α := fun _ => I) (Fin.cons t p) j a)
        simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.tail_def]

private theorem matrix_trace_list_prod {k I : Type*} [CommSemiring k] [Fintype I] [DecidableEq I]
    {m : ℕ} (T : Fin (m + 1) → Matrix I I k) :
    Matrix.trace (List.ofFn T).prod =
      ∑ p : Fin (m + 1) → I, ∏ a : Fin (m + 1), T a (p a) (p (finRotate (m + 1) a)) := by
  classical
  let e : (I × (Fin m → I)) ≃ (Fin (m + 1) → I) := Fin.consEquiv fun _ => I
  rw [Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, matrix_list_prod_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro a _
  change T a (Fin.cons (α := fun _ => I) i p a) (Fin.snoc (α := fun _ => I) p i a) =
    T a (Fin.cons (α := fun _ => I) i p a) (Fin.cons (α := fun _ => I) i p (finRotate (m + 1) a))
  congr 1
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp
  · have hrot : finRotate (m + 1) a.castSucc = a.succ := finRotate_of_lt a.isLt
    rw [hrot, Fin.cons_succ, Fin.snoc_castSucc]

/-- On a finite-dimensional space, a tensor endomorphism followed on the
right by the forward cyclic shift has the trace of the ordered composition
of its factors. -/
def CyclicTensorTraceStatement : Prop :=
  ∀ (k : Type uK) [Field k] (V : Type uV) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (m : ℕ) (T : Fin (m + 1) → Module.End k V),
    let S := PiTensorProduct.reindex k (fun _ : Fin (m + 1) => V) (finRotate (m + 1)).symm
    LinearMap.trace k (⨂[k] _ : Fin (m + 1), V) ((PiTensorProduct.map T).comp S.toLinearMap) =
      LinearMap.trace k V (List.ofFn T).prod

/-- In a tensor basis, the shift pairs the column at one coordinate with
the row at the next. Summing over the basis gives the trace of the
matrix product in the original order. -/
theorem cyclicTensorTrace : CyclicTensorTraceStatement.{uK, uV} := by
  classical
  intro k _ V _ _ _ m T S
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct fun _ : Fin (m + 1) => b),
    LinearMap.trace_eq_matrix_trace k b]
  change _ = Matrix.trace ((LinearMap.toMatrixAlgEquiv b) (List.ofFn T).prod)
  rw [map_list_prod, List.map_ofFn, matrix_trace_list_prod]
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  have hS : S (PiTensorProduct.tprod k fun i => b (p i)) =
      PiTensorProduct.tprod k (fun i => b (p (finRotate (m + 1) i))) := by
    simp [S]
  rw [hS, PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  simp only [LinearMap.toMatrixAlgEquiv_apply]

namespace FiniteRankEnd

/-- A tensor endomorphism with a common finite-dimensional factorization can
be contracted after a cyclic shift on the original space. -/
theorem trace_factorized_cyclicTensor {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uK} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {m : ℕ} (f : Fin (m + 1) → V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin (m + 1) => V) (finRotate (m + 1)).symm
    trace (ofFactorization ((PiTensorProduct.map f).comp S.toLinearMap)
      (PiTensorProduct.map fun _ => g)) =
      LinearMap.trace ℂ W (List.ofFn fun i => (f i).comp g).prod := by
  intro S
  let S' := PiTensorProduct.reindex ℂ (fun _ : Fin (m + 1) => W) (finRotate (m + 1)).symm
  let G : (⨂[ℂ] _ : Fin (m + 1), W) →ₗ[ℂ] ⨂[ℂ] _ : Fin (m + 1), V :=
    PiTensorProduct.map fun _ => g
  have hcomm : S.toLinearMap.comp G = G.comp S'.toLinearMap := by
    ext v
    simp [S, S', G, PiTensorProduct.map_tprod]
  rw [trace_ofFactorization, LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc]
  change LinearMap.trace ℂ _
    (((PiTensorProduct.map f).comp (PiTensorProduct.map fun _ => g)).comp S'.toLinearMap) = _
  rw [← PiTensorProduct.map_comp]
  exact cyclicTensorTrace ℂ W m (fun i => (f i).comp g)

end FiniteRankEnd

end Langlands
