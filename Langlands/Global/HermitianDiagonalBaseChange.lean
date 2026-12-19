import Langlands.Global.HermitianDiagonalChart
import Langlands.Global.HermitianLineUnitary
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension

/-! # Scalar extension of diagonal adjoint charts -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.KottwitzLocal Matrix
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel

variable {k B D ι : Type} [CommRing k] [Ring B] [Ring D] [Algebra k B] [Algebra k D]
    [Fintype ι] [DecidableEq ι] (e : B ≃ₐ[k] Matrix ι ι D)
    (S : Type) [CommRing S] [Algebra k S]

/-- Extend a chart by taking tensors entry by entry. -/
def tensorMatrixChart : (S ⊗[k] B) ≃ₐ[S] Matrix ι ι (S ⊗[k] D) :=
  AlgEquiv.ofRingEquiv (f := ((Algebra.TensorProduct.congr
    (AlgEquiv.refl : S ≃ₐ[k] S) e).trans (tensorMatrixEquiv k D S)).toRingEquiv) fun s => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      change tensorMatrixEquiv k D S (s ⊗ₜ[k] e 1) = _
      rw [map_one, Matrix.algebraMap_eq_diagonal]
      ext i j
      rw [tensorMatrixEquiv_tmul]
      by_cases h : i = j
      · subst j
        rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        rfl
      · simp [h]

@[simp] theorem tensorMatrixChart_tmul (s : S) (x : B) (i j : ι) :
    tensorMatrixChart e S (s ⊗ₜ[k] x) i j = s ⊗ₜ[k] e x i j :=
  tensorMatrixEquiv_tmul k D S s (e x) i j

/-- The extended chart acts on columns obtained by tensoring with a scalar. -/
theorem tensorMatrixChart_mulVec (s t : S) (x : B) (v : ι → D) :
    tensorMatrixChart e S (s ⊗ₜ[k] x) *ᵥ (fun i => t ⊗ₜ[k] v i) =
      fun i => (s * t) ⊗ₜ[k] (e x *ᵥ v) i := by
  funext i
  simp only [mulVec, dotProduct, tensorMatrixChart_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.tmul_sum]

namespace IsDiagonalChart
variable {e} {τ : AlgebraInvolution k B} {θ : AlgebraInvolution k D} {c : ι → D}
    (h : IsDiagonalChart τ θ e c)

include h in
theorem baseChange :
    IsDiagonalChart (τ.baseChange S) (θ.baseChange S) (tensorMatrixChart e S)
      (fun i => (1 : S) ⊗ₜ[k] c i) := by
  refine ⟨fun i => (h.units i).map (Algebra.TensorProduct.includeRight : D →ₐ[k] S ⊗[k] D),?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    ext i j
    have he := congrArg (fun A : Matrix ι ι D => A i j) (h.adjoint y)
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, AlgebraInvolution.matrixStar_apply] at he
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, AlgebraInvolution.matrixStar_apply,
      tensorMatrixChart_tmul, AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, he]
  | add x y hx hy =>
    rw [map_add, AlgebraInvolution.apply_add, AlgebraInvolution.apply_add, map_add,
      add_mul, mul_add, hx, hy]

end IsDiagonalChart

section Rational
variable {A K : Type} [Ring A] [Ring K] [Algebra ℚ A] [Algebra ℚ K]
    {τ : AlgebraInvolution ℚ A} {θ : AlgebraInvolution ℚ K} {f : A ≃ₐ[ℚ] Matrix ι ι K}
    {d : ι → K} (h : IsDiagonalChart τ θ f d)
    (T : Type) [CommRing T] [Algebra ℚ T]

theorem IsDiagonalChart.isometryEquiv_extendUnitary (g : τ.unitary) (s : T) (v : ι → K) :
    ((h.baseChange T).isometryEquiv (extendUnitary τ T g)).val (fun i => s ⊗ₜ[ℚ] v i) =
      fun i => s ⊗ₜ[ℚ] (h.isometryEquiv g).val v i := by
  change tensorMatrixChart f T ((1 : T) ⊗ₜ[ℚ] g.val.val) *ᵥ (fun i => s ⊗ₜ[ℚ] v i) =
    (fun i => s ⊗ₜ[ℚ] (f g.val.val *ᵥ v) i)
  rw [tensorMatrixChart_mulVec, one_mul]
end Rational

end Langlands.Global.WeilSiegel
