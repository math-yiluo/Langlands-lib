import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Rational approximation in a scalar-extended space of maps -/

noncomputable section

open scoped TensorProduct

namespace Langlands.PadicTensor

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Type*} [AddCommGroup U] [Module ℚ U]
  {V W : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rational parameters in an ℓ-adic family, evaluated as matrices
with respect to a common index set for the two bases. -/
def rationalMatrices (f : ℚ_[ℓ] ⊗[ℚ] U →ₗ[ℚ_[ℓ]] V →ₗ[ℚ_[ℓ]] W)
    (b : Module.Basis ι ℚ_[ℓ] V) (c : Module.Basis ι ℚ_[ℓ] W) :
    U →ₗ[ℚ] Matrix ι ι ℚ_[ℓ] :=
  (((LinearMap.toMatrix b c).toLinearMap.comp f).restrictScalars ℚ).comp
    (TensorProduct.mk ℚ ℚ_[ℓ] U 1)

theorem matrix_mem_closure (f : ℚ_[ℓ] ⊗[ℚ] U →ₗ[ℚ_[ℓ]] V →ₗ[ℚ_[ℓ]] W)
    (b : Module.Basis ι ℚ_[ℓ] V) (c : Module.Basis ι ℚ_[ℓ] W) (z : ℚ_[ℓ] ⊗[ℚ] U) :
    LinearMap.toMatrix b c (f z) ∈ closure (Set.range (rationalMatrices f b c)) := by
  let R := rationalMatrices f b c
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [map_add, map_add]
    exact (R.range.toAddSubgroup.topologicalClosure).add_mem hz hw
  | tmul a u =>
    have h : a ⊗ₜ[ℚ] u = a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] u) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul]
    apply map_mem_closure (continuous_id.smul (continuous_const (y := R u)))
      (Padic.denseRange_ratCast ℓ a)
    rintro _ ⟨q, rfl⟩
    refine ⟨q • u, ?_⟩
    change R (q • u) = (q : ℚ_[ℓ]) • R u
    rw [map_smul, Rat.cast_smul_eq_qsmul]

/-- A bijection in the ℓ-adic family can be replaced by one at a rational
parameter. No finiteness of the parameter space is required. -/
theorem exists_bijective [FiniteDimensional ℚ_[ℓ] V]
    (f : ℚ_[ℓ] ⊗[ℚ] U →ₗ[ℚ_[ℓ]] V →ₗ[ℚ_[ℓ]] W)
    (z : ℚ_[ℓ] ⊗[ℚ] U) (hz : Function.Bijective (f z)) :
    ∃ u : U, Function.Bijective (f (1 ⊗ₜ[ℚ] u)) := by
  let e := LinearEquiv.ofBijective (f z) hz
  let b := Module.finBasis ℚ_[ℓ] V
  let m := LinearMap.toMatrixAlgEquiv b
  let g := (LinearMap.llcomp ℚ_[ℓ] V W V e.symm.toLinearMap).comp f
  have hg : g z = 1 := by
    ext v
    exact e.symm_apply_apply v
  have hm := matrix_mem_closure g b b z
  rw [hg, LinearMap.toMatrix_one] at hm
  have ho : IsOpen {a : Matrix (Fin (Module.finrank ℚ_[ℓ] V)) (Fin (Module.finrank ℚ_[ℓ] V)) ℚ_[ℓ] |
      a.det ≠ 0} := isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (closure_inter_open_nonempty_iff ho).mp ⟨1, hm, by
    change (1 : Matrix _ _ ℚ_[ℓ]).det ≠ 0
    simp⟩
  have hi : IsUnit (m (g (1 ⊗ₜ[ℚ] u))) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
  have hj : Function.Bijective (g (1 ⊗ₜ[ℚ] u)) := by
    apply (Module.End.isUnit_iff _).mp
    simpa only [AlgEquiv.symm_apply_apply] using hi.map m.symm
  refine ⟨u, ?_⟩
  convert e.bijective.comp hj using 1
  ext v
  exact (e.apply_symm_apply _).symm

end Langlands.PadicTensor
