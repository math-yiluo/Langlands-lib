import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Averaged bilinear forms on the dual of a lattice

Let `X` be a free abelian group of finite rank with a basis `(b_j)_{j ∈ J}`, let `W` be a finite
group acting on `X` through `ρ : W → GL(X)`, and let `K` be a field. On the `K`-vector space
`Hom(X, K)` the formula
`q(U, V) = ∑_{w ∈ W} ∑_{j ∈ J} U(ρ(w) b_j) V(ρ(w) b_j)`
defines a symmetric bilinear form, invariant under precomposition with every `ρ(g)`. This is the
classical averaging of the standard form `∑_j U(b_j) V(b_j)` over the finite group `W`.

In the dual basis of `Hom(X, K)` (the coordinate functions of `b`), the Gram matrix of `q` is the
image in `K` of the integral matrix `∑_w (M_w)ᵀ M_w`, where `M_w` is the matrix of `ρ(w)` in the
basis `b`. This integral matrix is positive definite, since `vᵀ (∑_w (M_w)ᵀ M_w) v` is the sum
of the squared lengths of the vectors `M_w v` and the term `w = 1` is `|v|²`. Its determinant is
therefore a nonzero integer, so `q` is nondegenerate when `K` has characteristic zero. -/

noncomputable section

namespace Langlands.LinearAlgebra.AveragedForm

open Matrix

variable {X : Type*} [AddCommGroup X] {J : Type*} [Fintype J]
  (b : Module.Basis J ℤ X) {W : Type*} [Group W] [Fintype W] (ρ : W →* (X ≃ₗ[ℤ] X))
  (K : Type*) [Field K]

/-- The form `q(U, V) = ∑_{w ∈ W} ∑_j U(ρ(w) b_j) V(ρ(w) b_j)` on `Hom(X, K)`. -/
def averagedForm : LinearMap.BilinForm K (X →+ K) :=
  LinearMap.mk₂ K (fun U V => ∑ w, ∑ j, U (ρ w (b j)) * V (ρ w (b j)))
    (fun U U' V => by simp [add_mul, Finset.sum_add_distrib])
    (fun c U V => by simp [mul_assoc, Finset.mul_sum])
    (fun U V V' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c U V => by simp [mul_left_comm, Finset.mul_sum])

theorem averagedForm_apply (U V : X →+ K) :
    averagedForm b ρ K U V = ∑ w, ∑ j, U (ρ w (b j)) * V (ρ w (b j)) :=
  rfl

theorem averagedForm_isSymm : (averagedForm b ρ K).IsSymm :=
  ⟨fun U V => by
    simp only [averagedForm_apply]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => mul_comm _ _⟩

/-- The averaged form is invariant under precomposition with every `ρ(g)`. -/
theorem averagedForm_invariant (g : W) (U V : X →+ K) :
    averagedForm b ρ K (U.comp (ρ g).toLinearMap.toAddMonoidHom)
        (V.comp (ρ g).toLinearMap.toAddMonoidHom) =
      averagedForm b ρ K U V := by
  simp only [averagedForm_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w => ?_
  simp only [Equiv.coe_mulLeft, map_mul, LinearEquiv.mul_apply]

/-- Coordinates of a homomorphism `X → K` in the basis `b`. -/
def coordEquiv : (X →+ K) ≃ₗ[K] (J → K) where
  toFun U j := U (b j)
  invFun v := (b.constr ℤ v).toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv U := by
    have h : b.constr ℤ (fun j => U (b j)) = U.toIntLinearMap :=
      b.ext fun j => by rw [Module.Basis.constr_basis]; rfl
    ext x
    exact LinearMap.congr_fun h x
  right_inv v := by
    funext j
    exact Module.Basis.constr_basis b ℤ v j

/-- The basis of `Hom(X, K)` dual to `b`. -/
def dualBasis : Module.Basis J K (X →+ K) :=
  Module.Basis.ofEquivFun (coordEquiv b K)

variable [DecidableEq J]

theorem dualBasis_apply (k : J) (x : X) : dualBasis b K k x = (b.repr x k : K) := by
  rw [dualBasis, Module.Basis.coe_ofEquivFun]
  change b.constr ℤ (Function.update 0 k 1) x = _
  have h : b.constr ℤ (Function.update (0 : J → K) k 1) =
      (Int.castAddHom K).toIntLinearMap ∘ₗ (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun j => ?_
    rw [Module.Basis.constr_basis]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.lapply_apply, AddMonoidHom.coe_toIntLinearMap,
      Int.coe_castAddHom, Finsupp.single_apply, Function.update_apply, Pi.zero_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [h]
  rfl

/-- The matrix of `ρ(w)` in the basis `b`, with rows indexed by the source basis vectors. -/
def mat (w : W) : Matrix J J ℤ := fun j k => b.repr (ρ w (b j)) k

omit [Fintype J] [Fintype W] in
theorem mat_one : mat b ρ 1 = 1 := by
  ext j k
  simp [mat, Matrix.one_apply, Finsupp.single_apply]

/-- The integral Gram matrix `∑_w (M_w)ᵀ M_w`. -/
def gram : Matrix J J ℤ := ∑ w, (mat b ρ w)ᵀ * mat b ρ w

theorem toMatrix_averagedForm :
    LinearMap.BilinForm.toMatrix (dualBasis b K) (averagedForm b ρ K) =
      (Int.castRingHom K).mapMatrix (gram b ρ) := by
  ext k l
  rw [LinearMap.BilinForm.toMatrix_apply, averagedForm_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, gram, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualBasis_apply, dualBasis_apply, Matrix.transpose_apply, map_mul]
  rfl

theorem det_gram_ne_zero : (gram b ρ).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  have key : v ⬝ᵥ (gram b ρ *ᵥ v) = ∑ w, (mat b ρ w *ᵥ v) ⬝ᵥ (mat b ρ w *ᵥ v) := by
    rw [gram, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hgv, dotProduct_zero] at key
  have hnn : ∀ w ∈ (Finset.univ : Finset W), 0 ≤ (mat b ρ w *ᵥ v) ⬝ᵥ (mat b ρ w *ᵥ v) :=
    fun w _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp key.symm 1 (Finset.mem_univ _)
  rw [mat_one, Matrix.one_mulVec] at h1
  exact dotProduct_self_eq_zero.mp h1

/-- Over a field of characteristic zero the averaged form is nondegenerate. -/
theorem averagedForm_nondegenerate [CharZero K] : (averagedForm b ρ K).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (dualBasis b K), toMatrix_averagedForm,
    ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (det_gram_ne_zero b ρ)

end Langlands.LinearAlgebra.AveragedForm
