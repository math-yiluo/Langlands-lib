import Langlands.Algebra.HarishChandra.RootExponentialChart
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Root exponential coordinates on a Lie algebra
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

open RootExponentialChart
open scoped Matrix TensorProduct

noncomputable section

variable {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]

/-- Matrix of the adjoint endomorphism in a chosen basis. -/
def adjointMatrix (b : Module.Basis ι k L) (x : L) : Matrix ι ι k :=
  LinearMap.toMatrix b b (LieAlgebra.ad k L x)

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Extending scalars sends the adjoint matrix of `x` to the adjoint matrix
of `1 ⊗ x`. The matrix for `a ⊗ x` has the additional factor `a`. -/
theorem adjointMatrix_tmul (b : Module.Basis ι k L) (a : A) (x : L) :
    adjointMatrix (b.baseChange A) (a ⊗ₜ[k] x) =
      a • (adjointMatrix b x).map (algebraMap k A) := by
  apply Matrix.ext
  intro i j
  simp [adjointMatrix, LinearMap.toMatrix_apply, mul_comm, Algebra.smul_def]

section InnerExp

variable [Algebra ℚ A] {M : Type*} [LieRing M] [LieAlgebra A M]

/-- The Lie automorphism obtained by exponentiating a nilpotent adjoint. -/
def innerExp (x : M) (hx : IsNilpotent (LieAlgebra.ad A M x)) : M ≃ₗ⁅A⁆ M := by
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  exact (LieDerivation.ad A M x).exp (by simpa using hx)

theorem innerExp_toLinearMap (x : M) (hx : IsNilpotent (LieAlgebra.ad A M x)) :
    letI : Module ℚ M := Module.compHom M (algebraMap ℚ A)
    (innerExp x hx).toLinearEquiv.toLinearMap = IsNilpotent.exp (LieAlgebra.ad A M x) := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  ext y
  change innerExp x hx y = IsNilpotent.exp (LieAlgebra.ad A M x) y
  rw [innerExp, LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply]

theorem innerExp_apply_of_cube_eq_zero (x : M) (hx : IsNilpotent (LieAlgebra.ad A M x))
    (y : M) (hy : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    innerExp x hx y = y + ⁅x, y⁆ + algebraMap ℚ A (2 : ℚ)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  let D := LieAlgebra.ad A M x
  have hzero : (D ^ 3) • y = 0 := by
    change (D ^ 3) y = 0
    simpa [D, pow_succ', Module.End.mul_apply] using hy
  have hsum := IsNilpotent.exp_smul_eq_sum hzero hx
  change IsNilpotent.exp D y =
    ∑ i ∈ Finset.range 3, (i.factorial : ℚ)⁻¹ • (D ^ i) y at hsum
  change (innerExp x hx).toLinearEquiv.toLinearMap y = _
  rw [innerExp_toLinearMap, hsum]
  norm_num [Finset.sum_range_succ, pow_succ', Module.End.mul_apply, D]

theorem innerExp_apply_of_sq_eq_zero (x : M) (hx : (LieAlgebra.ad A M x) ^ 2 = 0)
    (y : M) : innerExp x ⟨2, hx⟩ y = y + ⁅x, y⁆ := by
  have h (z : M) : ⁅x, ⁅x, z⁆⁆ = 0 := by
    change ((LieAlgebra.ad A M x) * LieAlgebra.ad A M x) z = 0
    rw [← pow_two, hx]
    rfl
  rw [innerExp_apply_of_cube_eq_zero x ⟨2, hx⟩ y (h ⁅x, y⁆), h, smul_zero, add_zero]

theorem innerExp_matrix (b : Module.Basis ι A M) (x : M)
    (hx : IsNilpotent (LieAlgebra.ad A M x)) :
    LinearMap.toMatrix b b (innerExp x hx).toLinearEquiv.toLinearMap =
      IsNilpotent.exp (adjointMatrix b x) := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  rw [innerExp_toLinearMap]
  exact IsNilpotent.map_exp hx (LinearMap.toMatrixAlgEquiv b)

/-- Inner exponentials preserve every linear projection annihilating the
bracket. -/
theorem innerExp_preserves {V : Type*} [AddCommGroup V] [Module A V]
    (τ : M →ₗ[A] V) (hτ : ∀ x y : M, τ ⁅x, y⁆ = 0)
    (x : M) (hx : IsNilpotent (LieAlgebra.ad A M x)) (y : M) :
    τ (innerExp x hx y) = τ y := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  let D := LieAlgebra.ad A M x
  have hD : IsNilpotent D := hx
  obtain ⟨n, hn⟩ := hD
  have hn' : D ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  change τ ((innerExp x hx).toLinearEquiv.toLinearMap y) = _
  rw [innerExp_toLinearMap, IsNilpotent.exp_eq_sum hn', LinearMap.sum_apply, map_sum,
    Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range n,
      τ (((((i + 1).factorial : ℚ)⁻¹) • (D ^ (i + 1))) y) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply]
    change τ (algebraMap ℚ A _ • (D ^ (i + 1)) y) = 0
    rw [map_smul, pow_succ', Module.End.mul_apply]
    exact smul_eq_zero_of_right _ (hτ x _)
  rw [hsum, zero_add]
  simp

end InnerExp

variable (b : Module.Basis ι k L)

theorem isNilpotent_adjoint_tmul {x : L} {n : ℕ} (hx : adjointMatrix b x ^ n = 0)
    (a : A) : IsNilpotent (LieAlgebra.ad A (A ⊗[k] L) (a ⊗ₜ[k] x)) := by
  refine ⟨n, (LinearMap.toMatrixAlgEquiv (b.baseChange A)).injective ?_⟩
  rw [map_pow, map_zero]
  change adjointMatrix (b.baseChange A) (a ⊗ₜ[k] x) ^ n = 0
  rw [adjointMatrix_tmul, smul_pow, ← Matrix.map_pow, hx, Matrix.map_zero _ (map_zero _),
    smul_zero]

include b in
theorem adjoint_tmul_sq_eq_zero (a : A) (ha : a ^ 2 = 0) (x : L) :
    (LieAlgebra.ad A (A ⊗[k] L) (a ⊗ₜ[k] x)) ^ 2 = 0 := by
  apply (LinearMap.toMatrixAlgEquiv (b.baseChange A)).injective
  rw [map_pow, map_zero]
  change adjointMatrix (b.baseChange A) (a ⊗ₜ[k] x) ^ 2 = 0
  rw [adjointMatrix_tmul, smul_pow, ha, zero_smul]

/-- The matrix of a root exponential is the polynomial used in the chart. -/
theorem rootExp_matrix [Algebra ℚ A] (x : L) (n : ℕ)
    (hx : adjointMatrix b x ^ (n + 2) = 0) (a : A) :
    LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
      (innerExp (a ⊗ₜ[k] x) (isNilpotent_adjoint_tmul b hx a)).toLinearEquiv.toLinearMap =
      truncatedExp n ((adjointMatrix b x).map (algebraMap k A)) a := by
  rw [innerExp_matrix, adjointMatrix_tmul, truncatedExp_eq_exp]
  rw [← Matrix.map_pow, hx, Matrix.map_zero _ (map_zero _)]

theorem innerExp_tmul_constantCoeff [Algebra ℚ A] (x : L) (n : ℕ)
    (hx : adjointMatrix b x ^ (n + 2) = 0) (a : PowerSeries A)
    (ha : PowerSeries.constantCoeff a = 0) (y : PowerSeries A ⊗[k] L) (j : ι) :
    let E := innerExp (a ⊗ₜ[k] x) (isNilpotent_adjoint_tmul b hx a)
    PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr (E y) j) =
      PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr y j) := by
  let c := b.baseChange (PowerSeries A)
  let E := innerExp (a ⊗ₜ[k] x) (isNilpotent_adjoint_tmul b hx a)
  change PowerSeries.constantCoeff (c.repr (E.toLinearEquiv.toLinearMap y) j) =
    PowerSeries.constantCoeff (c.repr y j)
  have h := LinearMap.toMatrix_mulVec_repr c c E.toLinearEquiv.toLinearMap y
  rw [rootExp_matrix b x n hx a] at h
  rw [← congrFun h j, RingHom.map_mulVec, map_truncatedExp, ha,
    truncatedExp_zero, Matrix.one_mulVec]
  rfl

section Product

variable (x : ι → L) (N : ι → ℕ) (hN : ∀ i, adjointMatrix b (x i) ^ (N i + 2) = 0)

/-- Compose the adjoint exponentials in the order of the coordinate chart. -/
def innerProduct [Algebra ℚ A] (z : ι → A) (roots : List ι) :
    (A ⊗[k] L) ≃ₗ⁅A⁆ (A ⊗[k] L) :=
  roots.foldr (fun i E => E.trans (innerExp (z i ⊗ₜ[k] x i)
    (isNilpotent_adjoint_tmul b (hN i) (z i)))) (LieEquiv.refl)

theorem innerProduct_repr [Algebra ℚ A] (z : ι → A) (roots : List ι) (y : A ⊗[k] L) :
    (b.baseChange A).repr (innerProduct b x N hN z roots y) =
      product (fun i => (adjointMatrix b (x i)).map (algebraMap k A)) N z roots
        ((b.baseChange A).repr y) := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
      let E := innerExp (z i ⊗ₜ[k] x i) (isNilpotent_adjoint_tmul b (hN i) (z i))
      change ((b.baseChange A).repr
        (E.toLinearEquiv.toLinearMap (innerProduct b x N hN z roots y)) : ι → A) = _
      rw [← LinearMap.toMatrix_mulVec_repr (b.baseChange A) (b.baseChange A)
        E.toLinearEquiv.toLinearMap, rootExp_matrix b (x i) (N i) (hN i), ih]
      rfl

theorem innerProduct_preserves [Algebra ℚ A] {V : Type*} [AddCommGroup V] [Module A V]
    (z : ι → A) (roots : List ι) (τ : (A ⊗[k] L) →ₗ[A] V)
    (hτ : ∀ p q : A ⊗[k] L, τ ⁅p, q⁆ = 0) (y : A ⊗[k] L) :
    τ (innerProduct b x N hN z roots y) = τ y := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
      simp only [innerProduct, List.foldr_cons, LieEquiv.trans_apply] at ih ⊢
      rw [innerExp_preserves τ hτ, ih]

theorem innerProduct_constantCoeff [Algebra ℚ A] (z : ι → PowerSeries A) (roots : List ι)
    (hz : ∀ i ∈ roots, PowerSeries.constantCoeff (z i) = 0)
    (y : PowerSeries A ⊗[k] L) (j : ι) :
    PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr
        (innerProduct b x N hN z roots y) j) =
      PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr y j) := by
  rw [innerProduct_repr]
  exact constantCoeff_product _ _ _ _ _ hz j

end Product

section Comparison

variable {M : Type*} [LieRing M] [LieAlgebra (PowerSeries A) M]

/-- A Lie equivalence equal to the identity at the constant term preserves
the labelled adjoint eigenvalues of elements diagonal in the chosen basis. -/
theorem eq_eigenvalues_of_equiv (c : Module.Basis ι (PowerSeries A) M)
    (E : M ≃ₗ⁅PowerSeries A⁆ M) (x y : M) (hxy : E x = y)
    (hE : ∀ z j, PowerSeries.constantCoeff (c.repr (E z) j) =
      PowerSeries.constantCoeff (c.repr z j))
    (a d : ι → PowerSeries A)
    (ha : adjointMatrix c x = Matrix.diagonal a) (hd : adjointMatrix c y = Matrix.diagonal d) :
    d = a := by
  let e := E.toLinearEquiv.toLinearMap
  have he : (LieAlgebra.ad (PowerSeries A) M y).comp e =
      e.comp (LieAlgebra.ad (PowerSeries A) M x) := by
    apply LinearMap.ext
    intro z
    change ⁅y, E z⁆ = E ⁅x, z⁆
    rw [E.map_lie x z, hxy]
  have hm := congrArg (LinearMap.toMatrix c c) he
  change LinearMap.toMatrix c c ((LieAlgebra.ad (PowerSeries A) M y).comp e) =
    LinearMap.toMatrix c c (e.comp (LieAlgebra.ad (PowerSeries A) M x)) at hm
  simp only [LinearMap.toMatrix_comp c c c] at hm
  change adjointMatrix c y * LinearMap.toMatrix c c e =
    LinearMap.toMatrix c c e * adjointMatrix c x at hm
  rw [ha, hd] at hm
  apply eq_of_diagonal_intertwining d a _ _ hm
  intro j
  rw [LinearMap.toMatrix_apply]
  change PowerSeries.constantCoeff (c.repr (E (c j)) j) = 1
  rw [hE, Module.Basis.repr_self, Finsupp.single_eq_same, map_one]

end Comparison

end
end Langlands.Algebra.HarishChandra.LieRootChart
