import Langlands.Algebra.HarishChandra.CartanArcComparison
import Langlands.Algebra.HarishChandra.RankOneSlicePolynomial
import Langlands.Algebra.HarishChandra.RootArcLocalization

/-!
# Coordinates in a Cartan and root basis
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

open RootExponentialChart GenericRootArc RootArcLocalization
open scoped Matrix TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]

/-- An indexed basis adapted to the Cartan decomposition, with the adjoint
weights and the nilpotence of the root adjoints. -/
structure Data (k L ι : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] where
  basis : Module.Basis ι k L
  roots : List ι
  nodup : roots.Nodup
  weight : ι → ι → k
  weight_zero : ∀ i j, j ∈ roots → weight i j = 0
  diagonal : ∀ j ∉ roots, adjointMatrix basis (basis j) = Matrix.diagonal (fun i => weight i j)
  weight_ne_zero : ∀ i ∈ roots, weight i ≠ 0
  nilpotent : ∀ i ∈ roots, IsNilpotent (LieAlgebra.ad k L (basis i))

namespace Data

variable (C : Data k L ι)

/-- The direction in a root column, with zero used in the Cartan columns. -/
def direction (i : ι) : L := if i ∈ C.roots then C.basis i else 0

abbrev matrix (i : ι) : Matrix ι ι k := adjointMatrix C.basis (C.direction i)

theorem isNilpotent_matrix (i : ι) : IsNilpotent (C.matrix i) := by
  unfold matrix direction
  split_ifs with hi
  · exact (C.nilpotent i hi).map (LinearMap.toMatrixAlgEquiv C.basis)
  · exact (show IsNilpotent (LieAlgebra.ad k L (0 : L)) by simp).map
      (LinearMap.toMatrixAlgEquiv C.basis)

def exponent (i : ι) : ℕ := (C.isNilpotent_matrix i).choose

theorem matrix_pow (i : ι) : C.matrix i ^ (C.exponent i + 2) = 0 := by
  rw [pow_add, show C.matrix i ^ C.exponent i = 0 from (C.isNilpotent_matrix i).choose_spec,
    zero_mul]

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Recover an element from its coordinates after any scalar extension. -/
def vector : (ι → A) ≃ₗ[A] A ⊗[k] L := (C.basis.baseChange A).equivFun.symm

@[simp] theorem repr_vector (v : ι → A) :
    ((C.basis.baseChange A).repr (C.vector v) : ι → A) = v :=
  (C.basis.baseChange A).equivFun.apply_symm_apply v

theorem vector_eq_sum (v : ι → A) : C.vector v = ∑ j, v j ⊗ₜ[k] C.basis j := by
  simp [vector, Module.Basis.equivFun_symm_apply, Module.Basis.baseChange_apply,
    ← TensorProduct.tmul_eq_smul_one_tmul]

@[simp] theorem repr_tmul_basis (a : A) (i : ι) :
    ((C.basis.baseChange A).repr (a ⊗ₜ[k] C.basis i) : ι → A) = Pi.single i a := by
  funext j
  rw [Module.Basis.baseChange_repr_tmul, C.basis.repr_self]
  by_cases hj : i = j <;> simp [hj, Algebra.smul_def]

theorem adjointMatrix_vector (v : ι → A) :
    adjointMatrix (C.basis.baseChange A) (C.vector v) =
      ∑ j, v j • (adjointMatrix C.basis (C.basis j)).map (algebraMap k A) := by
  rw [vector_eq_sum]
  let a := (LinearMap.toMatrix (C.basis.baseChange A) (C.basis.baseChange A)).toLinearMap.comp
    (LieAlgebra.ad A (A ⊗[k] L)).toLinearMap
  change a (∑ j, v j ⊗ₜ[k] C.basis j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => adjointMatrix_tmul _ _ _

def weightValue (i : ι) : (ι → A) →ₗ[A] A :=
  RankOneSlice.linearForm (algebraMap k A) (C.weight i)

theorem adjointMatrix_cartan (v : ι → A) (hv : ∀ j ∈ C.roots, v j = 0) :
    adjointMatrix (C.basis.baseChange A) (C.vector v) =
      Matrix.diagonal (fun i => C.weightValue i v) := by
  rw [adjointMatrix_vector]
  apply Matrix.ext
  intro i l
  by_cases hil : i = l
  · subst l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
      weightValue, RankOneSlice.linearForm_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ C.roots
    · rw [hv j hj, C.weight_zero i j hj, map_zero, mul_zero, zero_mul]
    · rw [C.diagonal j hj, Matrix.diagonal_apply_eq, mul_comm]
  · rw [Matrix.diagonal_apply_ne _ hil]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ C.roots
    · rw [hv j hj, zero_smul]
    · rw [C.diagonal j hj, Matrix.diagonal_apply_ne _ hil, map_zero, smul_zero]

theorem lie_cartan_tmul (v : ι → A) (hv : ∀ j ∈ C.roots, v j = 0) (i : ι) (a : A) :
    ⁅C.vector v, a ⊗ₜ[k] C.basis i⁆ = (C.weightValue i v * a) ⊗ₜ[k] C.basis i := by
  let b := C.basis.baseChange A
  apply b.equivFun.injective
  change (b.repr ((LieAlgebra.ad A (A ⊗[k] L) (C.vector v)) (a ⊗ₜ[k] C.basis i)) : ι → A) =
    (b.repr ((C.weightValue i v * a) ⊗ₜ[k] C.basis i) : ι → A)
  rw [← LinearMap.toMatrix_mulVec_repr b b]
  change adjointMatrix (C.basis.baseChange A) (C.vector v) *ᵥ
    (C.basis.baseChange A).repr (a ⊗ₜ[k] C.basis i) = _
  rw [C.adjointMatrix_cartan v hv, C.repr_tmul_basis, show
    (b.repr ((C.weightValue i v * a) ⊗ₜ[k] C.basis i) : ι → A) = _ from C.repr_tmul_basis _ i,
    Matrix.diagonal_mulVec_single]

theorem rootColumn (v : ι → A) (hv : ∀ j ∈ C.roots, v j = 0) {i : ι} (hi : i ∈ C.roots) :
    (C.matrix i).map (algebraMap k A) *ᵥ v = Pi.single i (-C.weightValue i v) := by
  let b := C.basis.baseChange A
  have hm := adjointMatrix_tmul C.basis (1 : A) (C.basis i)
  rw [one_smul] at hm
  rw [matrix, direction, ite_eq_left hi, ← hm]
  conv_lhs => rw [← C.repr_vector v]
  change LinearMap.toMatrix b b (LieAlgebra.ad A (A ⊗[k] L) (1 ⊗ₜ[k] C.basis i)) *ᵥ
    b.repr (C.vector v) = _
  rw [LinearMap.toMatrix_mulVec_repr]
  change ((C.basis.baseChange A).repr ⁅(1 : A) ⊗ₜ[k] C.basis i, C.vector v⁆ : ι → A) = _
  rw [← lie_skew, C.lie_cartan_tmul v hv i 1, mul_one, ← TensorProduct.neg_tmul, C.repr_tmul_basis]

end Data
end
end Langlands.Algebra.HarishChandra.LieRootChart
