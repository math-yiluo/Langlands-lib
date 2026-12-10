import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Algebra.RealAdjointParameters
import Langlands.Representation.RealReductive.UnitaryLieOrbitalCommDeriv
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The transverse quadratic term on a real adjoint slice -/

noncomputable section

open Filter Module TopologicalSpace
open scoped ContDiff Polynomial
open Langlands.Algebra

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The determinant of the centralizer action on the transverse adjoint range. -/
def adjointTransverseDeterminant (s : L) (x : adjointCentralizer (K := ℝ) s) : ℝ :=
  LinearMap.det (adjointCentralizerTransverseAction s x)

variable {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

variable {ι : Type*} [Fintype ι]

/-- The bracket contraction of the inverse transverse adjoint action with
a basis and a family of dual vectors in the transverse range. -/
def adjointTransverseDrift (a : P ≃ₗ[ℝ] P) (b : Basis ι ℝ P) (c : ι → P) : L :=
  ∑ i, ⁅(a.symm (b i) : L), (c i : L)⁆

/-- Infinitesimal adjoint invariance converts the Hessian contraction in the
orbit directions into a first derivative along the transverse drift vector. -/
theorem sum_iteratedFDeriv_two_transverse_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : L → E} {x : Z} (hf : ContDiffAt ℝ 2 F (x : L))
    (hF : ∀ u : L, ∀ᶠ y in nhds (x : L), fderiv ℝ F y ⁅u, y⁆ = 0)
    (a : P ≃ₗ[ℝ] P) (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x)
    (b : Basis ι ℝ P) (c : ι → P) :
    (∑ i, iteratedFDeriv ℝ 2 F (x : L) (Fin.snoc (fun _ : Fin 1 ↦ (c i : L)) (b i : L))) =
      fderiv ℝ F (x : L) (adjointTransverseDrift a b c) := by
  rw [adjointTransverseDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := -(a.symm (b i) : L)
  have hu : ⁅u, (x : L)⁆ = (b i : L) := by
    dsimp only [u]
    rw [neg_lie, lie_skew, ← coe_adjointCentralizerTransverseAction_apply, ← ha]
    simp
  have h := Langlands.RealReductive.iteratedFDeriv_snoc_eq_of_fderiv_linear_eq_zero
    (continuousRealLieAdjoint u) (k := 1) (by simpa using hf)
    (by simpa only [continuousRealLieAdjoint_apply] using hF u)
    (fun _ : Fin 1 ↦ (c i : L))
  rw [continuousRealLieAdjoint_apply, hu] at h
  rw [Fin.sum_univ_one, iteratedFDeriv_one_apply, Function.update_self,
    continuousRealLieAdjoint_apply] at h
  simpa only [Nat.reduceAdd, u, neg_lie, map_neg, neg_neg] using h

/-- Pairing the transverse drift with a direction in the centralizer gives
the trace of the transverse adjoint action in that direction composed with
the inverse action at the base point. -/
theorem bilinForm_adjointTransverseDrift_eq_trace
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hSymm : B.IsSymm)
    (a : P ≃ₗ[ℝ] P) (b : Basis ι ℝ P) (c : ι → P)
    (hc : ∀ i (v : P), B (v : L) (c i : L) = b.repr v i) (y : Z) :
    B (adjointTransverseDrift a b c) (y : L) =
      LinearMap.trace ℝ P (adjointCentralizerTransverseAction s y * (a.symm : P →ₗ[ℝ] P)) := by
  classical
  rw [adjointTransverseDrift, map_sum, LinearMap.sum_apply,
    LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, ← hc]
  rw [coe_adjointCentralizerTransverseAction_apply, hB]
  change -B (c i : L) ⁅(a.symm (b i) : L), (y : L)⁆ =
    B ⁅(y : L), (a.symm (b i) : L)⁆ (c i : L)
  rw [← lie_skew (y : L) (a.symm (b i) : L), map_neg, LinearMap.neg_apply, hSymm.eq]

private theorem hasDerivAt_det_one_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (M : V →ₗ[ℝ] V) :
    HasDerivAt (fun t : ℝ ↦ LinearMap.det (1 + t • M)) (LinearMap.trace ℝ V M) 0 := by
  classical
  let b := Module.finBasis ℝ V
  let N := LinearMap.toMatrix b b M
  let q := Matrix.det (1 + (Polynomial.X : ℝ[X]) • N.map Polynomial.C)
  have heval (t : ℝ) : q.eval t = LinearMap.det (1 + t • M) := by
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
    change (Polynomial.evalRingHom t) q = Matrix.det (1 + t • N)
    dsimp only [q]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [mul_comm (N i j) t]
    congr 1
    split <;> simp only [Polynomial.eval_one, Polynomial.eval_zero]
  have hq : q.derivative.eval 0 = LinearMap.trace ℝ V M := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    exact Matrix.derivative_det_one_add_X_smul N
  simpa only [heval, hq] using q.hasDerivAt (0 : ℝ)

/-- The logarithmic derivative of the transverse determinant along an
affine line in the centralizer is an inverse-action trace. -/
theorem hasDerivAt_log_adjointTransverseDeterminant
    {x : Z} (a : P ≃ₗ[ℝ] P) (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x)
    (y : Z) :
    HasDerivAt (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|)
      (LinearMap.trace ℝ P (adjointCentralizerTransverseAction s y * (a.symm : P →ₗ[ℝ] P))) 0 := by
  let M := (a.symm : P →ₗ[ℝ] P) * adjointCentralizerTransverseAction s y
  have hdet (t : ℝ) : adjointTransverseDeterminant s x * LinearMap.det (1 + t • M) =
      adjointTransverseDeterminant s (x + t • y) := by
    unfold adjointTransverseDeterminant
    rw [← LinearMap.det_comp, map_add, map_smul, ← ha]
    congr 1
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    change a (v + t • a.symm (adjointCentralizerTransverseAction s y v)) =
      a v + t • adjointCentralizerTransverseAction s y v
    rw [map_add, map_smul, a.apply_symm_apply]
  have htrace : LinearMap.trace ℝ P M =
      LinearMap.trace ℝ P (adjointCentralizerTransverseAction s y * (a.symm : P →ₗ[ℝ] P)) :=
    LinearMap.trace_mul_comm ℝ _ _
  have h' : HasDerivAt (fun t : ℝ ↦ adjointTransverseDeterminant s (x + t • y))
      (adjointTransverseDeterminant s x *
        LinearMap.trace ℝ P (adjointCentralizerTransverseAction s y * (a.symm : P →ₗ[ℝ] P))) 0 := by
    simpa only [hdet, htrace] using
      (hasDerivAt_det_one_add_smul M).const_mul (adjointTransverseDeterminant s x)
  have hx : adjointTransverseDeterminant s x ≠ 0 := by
    rw [adjointTransverseDeterminant, ← ha]
    intro hzero
    have h := a.det_mul_det_symm
    rw [hzero, zero_mul] at h
    exact zero_ne_one h
  have h₀ : adjointTransverseDeterminant s (x + (0 : ℝ) • y) ≠ 0 := by simpa using hx
  simpa [hx, mul_div_cancel_left₀] using h'.log h₀

/-- The transverse drift paired with a slice direction is the derivative
of the logarithm of the absolute transverse determinant. -/
theorem bilinForm_adjointTransverseDrift_eq_deriv_log
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hSymm : B.IsSymm)
    {x : Z} (a : P ≃ₗ[ℝ] P) (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x)
    (b : Basis ι ℝ P) (c : ι → P)
    (hc : ∀ i (v : P), B (v : L) (c i : L) = b.repr v i) (y : Z) :
    B (adjointTransverseDrift a b c) (y : L) =
      deriv (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|) 0 := by
  rw [(hasDerivAt_log_adjointTransverseDeterminant a ha y).deriv]
  exact bilinForm_adjointTransverseDrift_eq_trace B hB hSymm a b c hc y

end Langlands.Archimedean
