import Langlands.CommutativeAlgebra.ProductDiscriminantStatement
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The trace pairing on a product -/

namespace Langlands.CommutativeAlgebra

universe u v w z

open Algebra Matrix

private theorem traceProduct (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) R (A i)) (x : ∀ i, A i) :
    Algebra.trace R (∀ i, A i) x = ∑ i, Algebra.trace R (A i) (x i) := by
  rw [trace_eq_matrix_trace (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_eq_matrix_trace (b i), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp only [diag_apply, leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply,
    Pi.mul_apply, Pi.single_eq_same]

/-- The trace matrix of a product in the standard product basis is block diagonal,
so its determinant factors over the components. -/
theorem productDiscriminant : ProductDiscriminantStatement.{u,v,w,z} := by
  intro R _ ι _ _ A _ _ κ _ _ b
  let gram := fun i => traceMatrix R (b i)
  have heq : traceMatrix R (Pi.basis b) = blockDiagonal' gram := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [traceMatrix_apply, traceForm_apply, traceProduct R b, Finset.sum_eq_single i]
    · by_cases h : i = k
      · subst k
        simp only [Pi.basis_apply, Pi.mul_apply, Pi.single_eq_same, blockDiagonal'_apply_eq,
          gram, traceMatrix_apply, traceForm_apply]
      · rw [blockDiagonal'_apply_ne gram j l h]
        simp [Pi.basis_apply, h]
    · intro r _ hr
      simp [Pi.basis_apply, hr]
    · simp
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [discr_def, heq, (blockTriangular_blockDiagonal' gram).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : κ i ≃ {x : Σ t, κ t // x.1 = i} :=
    { toFun := fun j => ⟨⟨i,j⟩, rfl⟩
      invFun := fun x => x.property ▸ x.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨t,j⟩, h⟩
        change t = i at h
        subst t
        rfl }
  have he : reindex e.symm e.symm ((blockDiagonal' gram).toSquareBlock Sigma.fst i) = gram i := by
    ext j l
    exact blockDiagonal'_apply_eq gram i j l
  change _ = (gram i).det
  rw [← he, det_reindex_self]

end Langlands.CommutativeAlgebra
