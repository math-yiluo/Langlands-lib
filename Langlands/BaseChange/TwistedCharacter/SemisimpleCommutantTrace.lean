import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The trace form on the commutant of a semisimple matrix -/

noncomputable section

namespace Langlands.BaseChange

open Matrix Module _root_.Polynomial

variable {F : Type*} [Field F]

/-- The kernel of a semisimple endomorphism of a finite-dimensional space has an invariant
complement, and every such complement lies in the range. -/
theorem exists_isCompl_ker_le_range {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : Module.End F V} (hf : f.IsSemisimple) :
    ∃ q : Submodule F V, IsCompl (LinearMap.ker f) q ∧ q ≤ LinearMap.range f := by
  obtain ⟨q, hq, hc⟩ := Module.End.isSemisimple_iff.mp hf (LinearMap.ker f) (by
    intro v hv
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
    rw [hv, map_zero])
  refine ⟨q, hc, ?_⟩
  let g : q →ₗ[F] q := f.restrict hq
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv' : (v : V) ∈ LinearMap.ker f ⊓ q :=
      ⟨LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hv)), v.2⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hv'
    exact (Submodule.mem_bot F).mpr (Subtype.ext hv')
  intro v hv
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hg) ⟨v, hv⟩
  exact ⟨w, congrArg Subtype.val hw⟩

/-- Polynomials in right multiplication by `a` are right multiplication by the polynomial in
`a`. -/
theorem aeval_mulRight_apply {B : Type*} [Ring B] [Algebra F B] (a : B) (q : F[X]) (y : B) :
    aeval (LinearMap.mulRight F a) q y = y * aeval a q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, LinearMap.add_apply, hq, hr, map_add, mul_add]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, LinearMap.pow_mulRight, Module.End.mul_apply,
      LinearMap.mulRight_apply, Module.algebraMap_end_apply, Algebra.smul_def, ← mul_assoc,
      Algebra.commutes c y, mul_assoc]

variable {n : ℕ}

/-- Left multiplication by a semisimple matrix is a semisimple endomorphism of the matrix
space. -/
theorem isSemisimple_mulLeft {X : Matrix (Fin n) (Fin n) F} (hX : IsSemisimpleMatrix X) :
    Module.End.IsSemisimple (LinearMap.mulLeft F X) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := minpoly F X)
  · rw [← Matrix.minpoly_toLin']
    exact Module.End.IsSemisimple.minpoly_squarefree hX
  · change aeval (Algebra.lmul F (Matrix (Fin n) (Fin n) F) X) (minpoly F X) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]

/-- Right multiplication by a semisimple matrix is a semisimple endomorphism of the matrix
space. -/
theorem isSemisimple_mulRight {X : Matrix (Fin n) (Fin n) F} (hX : IsSemisimpleMatrix X) :
    Module.End.IsSemisimple (LinearMap.mulRight F X) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := minpoly F X)
  · rw [← Matrix.minpoly_toLin']
    exact Module.End.IsSemisimple.minpoly_squarefree hX
  · ext Y : 1
    rw [aeval_mulRight_apply, minpoly.aeval, Matrix.mul_zero, LinearMap.zero_apply]

variable (F) in
/-- The commutator map `ad X : Y ↦ X Y - Y X` on square matrices. -/
def matrixCommutator (X : Matrix (Fin n) (Fin n) F) : Module.End F (Matrix (Fin n) (Fin n) F) :=
  LinearMap.mulLeft F X - LinearMap.mulRight F X

theorem matrixCommutator_apply (X Y : Matrix (Fin n) (Fin n) F) :
    matrixCommutator F X Y = X * Y - Y * X :=
  rfl

/-- The kernel of `ad X` is the commutant of `X`. -/
theorem mem_ker_matrixCommutator_iff {X Y : Matrix (Fin n) (Fin n) F} :
    Y ∈ LinearMap.ker (matrixCommutator F X) ↔ Commute X Y := by
  rw [LinearMap.mem_ker, matrixCommutator_apply, sub_eq_zero]
  rfl

/-- Over a perfect field, `ad X` is semisimple for a semisimple matrix `X`. -/
theorem isSemisimple_matrixCommutator [PerfectField F] {X : Matrix (Fin n) (Fin n) F}
    (hX : IsSemisimpleMatrix X) : Module.End.IsSemisimple (matrixCommutator F X) :=
  Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right X X)
    (isSemisimple_mulLeft hX) (isSemisimple_mulRight hX)

/-- **The trace form on the commutant of a semisimple matrix is nondegenerate.** Over a perfect
field, if `C` commutes with a semisimple matrix `X` and `tr(C Y) = 0` for every `Y` commuting
with `X`, then `C = 0`. The matrix space is the direct sum of the commutant (the kernel of
`ad X`) and an `ad X`-invariant complement inside the range of `ad X`, and `tr(C [X, W]) = 0`
for `C` in the commutant. -/
theorem eq_zero_of_trace_mul_eq_zero [PerfectField F] {X C : Matrix (Fin n) (Fin n) F}
    (hX : IsSemisimpleMatrix X) (hC : Commute X C)
    (h : ∀ Y, Commute X Y → (C * Y).trace = 0) : C = 0 := by
  obtain ⟨q, hc, hq⟩ := exists_isCompl_ker_le_range (isSemisimple_matrixCommutator hX)
  rw [Matrix.ext_iff_trace_mul_right]
  intro Z
  rw [Matrix.zero_mul, Matrix.trace_zero]
  have hZ : Z ∈ LinearMap.ker (matrixCommutator F X) ⊔ q := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.mp hZ
  rw [Matrix.mul_add, Matrix.trace_add, h k (mem_ker_matrixCommutator_iff.mp hk), zero_add]
  obtain ⟨W, rfl⟩ := hq hr
  rw [matrixCommutator_apply, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc C X W,
    ← hC.eq, Matrix.mul_assoc X C W, Matrix.trace_mul_comm X (C * W), Matrix.mul_assoc,
    sub_self]

end Langlands.BaseChange
