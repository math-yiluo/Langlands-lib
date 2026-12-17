import Langlands.Representation.RotationBasis
import Langlands.CommutativeAlgebra.EvaluationRows

/-! # Evaluation on the invariant lattice of a cyclic branch -/

noncomputable section
set_option autoImplicit false

universe u v w t i k z

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule Module Langlands.CommutativeAlgebra

namespace Langlands.Representation.OrbitProjection

variable {K : Type k} [Field K] {R : Type u} [CommRing R] [Algebra K R]
  {G : Type t} [Group G]
  {M : Type*} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  {N : Type v} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
  {ρ : _root_.Representation R G M} {r : M →ₗ[R] N} {s : G} {γ : N →ₗ[R] N}
  {V : Type w} [AddCommGroup V] [Module K V] {ι : Type i}
  {e : ℕ} {ζ : K} {τ : _root_.Representation K G V}
  {S : Type z} [CommRing S] [Algebra R S] [Algebra K S] [IsScalarTower K R S]

/-- Evaluate coefficients in an extension and take coordinates in a constant basis. -/
def tensorEvaluation (a : N →ₗ[R] S) (c : Basis ι K V) : N ⊗[K] V →ₗ[R] (ι → S) :=
  LinearMap.pi fun j => (TensorProduct.AlgebraTensorModule.rid K R S).toLinearMap.comp
    (map a (c.coord j))

@[simp]
theorem tensorEvaluation_tmul (a : N →ₗ[R] S) (c : Basis ι K V) (x : N) (y : V) (j : ι) :
    tensorEvaluation a c (x ⊗ₜ[K] y) j = a x * algebraMap K S (c.repr y j) := by
  simp only [tensorEvaluation, LinearMap.pi_apply, LinearMap.comp_apply, map_tmul,
    LinearEquiv.coe_coe, rid_tmul, Algebra.smul_def, Basis.coord_apply, mul_comm]

theorem tensorEvaluation_comp (a : N →ₗ[R] S) (c : Basis ι K V) (p : M →ₗ[R] N) :
    (tensorEvaluation a c).comp (coeffMap (K := K) V p) = tensorEvaluation (a.comp p) c := by
  ext x y j
  simp [coeffMap]

variable [Fintype ι] (h : OrbitProjection ρ r s γ) (b : CyclicEigenbasis ι (τ s) ζ e)
  (d : Basis (Fin e) R N) (hζ : IsPrimitiveRoot ζ e) (hd : ∀ j, γ (d j) = ζ ^ j.val • d j)
  (a : N →ₗ[R] S) (c : Basis ι K V) (u : S) (ha : ∀ j, a (d j) = u ^ j.val)
  [DecidableEq ι]

include ha in
theorem evaluationRows_invariantBasis :
    evaluationRows (h.invariantBasis b d hζ hd)
        ((tensorEvaluation (a.comp r) c).comp (diagonal ρ τ).invariants.subtype) =
      Matrix.of fun i j => u ^ (b.weight i).val *
        ((algebraMap K S).mapMatrix (LinearMap.toMatrix b.basis c LinearMap.id)).transpose i j := by
  ext i j
  rw [← tensorEvaluation_comp]
  simp only [evaluationRows, Matrix.of_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    project_invariantBasis, tensorEvaluation_tmul, ha, Matrix.transpose_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.id_apply]

include ha in
/-- The squared determinant of the normalized lattice measures the codimension of
inertia invariants, up to a unit on the base. -/
theorem det_invariantBasis_sq (t : R) (ht : u ^ e = algebraMap R S t)
    (B : V ≃ₗ[K] Dual K V) (hB : ∀ x y, B (τ s x) (τ s y) = B x y) :
    ∃ v : R, IsUnit v ∧
      (evaluationRows (h.invariantBasis b d hζ hd)
        ((tensorEvaluation (a.comp r) c).comp (diagonal ρ τ).invariants.subtype)).det ^ 2 =
        algebraMap R S (v * t ^ (finrank K V - finrank K (τ s).fixedSubmodule)) := by
  let A := LinearMap.toMatrix b.basis c (LinearMap.id : V →ₗ[K] V)
  have hA : IsUnit A.det := (LinearEquiv.refl K V).isUnit_det b.basis c
  refine ⟨algebraMap K R (A.det ^ 2), (hA.pow 2).map _, ?_⟩
  rw [evaluationRows_invariantBasis h b d hζ hd a c u ha, b.det_scaled_sq hζ B hB,
    Matrix.det_transpose, ← RingHom.map_det, ht, map_mul, ← IsScalarTower.algebraMap_apply K R S,
    map_pow, map_pow, mul_comm]

end Langlands.Representation.OrbitProjection
