import Langlands.Algebra.AlgebraHomFiniteConjugacy

/-! # The diagonal projector for two commuting field actions -/

noncomputable section

namespace Langlands.CentralSimple
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false

variable (K F : Type*) [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]

private theorem exists_diagonal : ∃ e : F ⊗[K] F,
    IsIdempotentElem e ∧ lmul' K e = 1 ∧
      ∀ a : F, (a ⊗ₜ[K] (1 : F)) * e = (1 ⊗ₜ[K] a) * e := by
  let := Langlands.Algebra.isSemisimpleRing_tensor_of_finiteReduced K F F
  let m := (lmul' K : F ⊗[K] F →ₐ[K] F)
  obtain ⟨d, hd, he⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker m)
  have hmd : m d = 0 := by
    change d ∈ RingHom.ker m
    rw [he]
    exact Ideal.subset_span (by simp)
  refine ⟨1 - d, hd.one_sub, ?_, ?_⟩
  · change m (1 - d) = 1
    rw [map_sub, map_one, hmd, sub_zero]
  · intro a
    have ha : a ⊗ₜ[K] (1 : F) - 1 ⊗ₜ[K] a ∈ RingHom.ker m := by
      rw [RingHom.mem_ker]
      simp [m]
    rw [he, Ideal.mem_span_singleton] at ha
    obtain ⟨z, hz⟩ := ha
    rw [← sub_eq_zero, ← sub_mul, hz, mul_comm d z, mul_assoc, mul_sub d, mul_one,
      hd.eq, sub_self, mul_zero]

/-- The diagonal summand of the tensor square of a finite field extension
in characteristic zero. -/
def diagonalProjector : F ⊗[K] F := (exists_diagonal K F).choose

variable {K F}

theorem diagonalProjector_idempotent : IsIdempotentElem (diagonalProjector K F) :=
  (exists_diagonal K F).choose_spec.1

@[simp] theorem diagonalProjector_mul : lmul' K (diagonalProjector K F) = 1 :=
  (exists_diagonal K F).choose_spec.2.1

theorem diagonalProjector_balance (a : F) :
    (a ⊗ₜ[K] (1 : F)) * diagonalProjector K F = (1 ⊗ₜ[K] a) * diagonalProjector K F :=
  (exists_diagonal K F).choose_spec.2.2 a

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : F ⊗[K] F →+* Module.End R V)

/-- On a representation of the tensor product the projector fixes exactly
those vectors on which the two actions agree. -/
theorem diagonalProjector_fixed_iff (v : V) : f (diagonalProjector K F) v = v ↔
    ∀ a : F, f (a ⊗ₜ[K] 1) v = f (1 ⊗ₜ[K] a) v := by
  constructor
  · intro hv a
    have h := congrArg (fun x => f x v) (diagonalProjector_balance (K := K) a)
    simpa only [map_mul, Module.End.mul_apply, hv] using h
  · intro hv
    have h (x : F ⊗[K] F) : f x v = f (1 ⊗ₜ[K] lmul' K x) v := by
      induction x using _root_.TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hx, hy]
      | tmul a b =>
        rw [show a ⊗ₜ[K] b = (1 ⊗ₜ[K] b) * (a ⊗ₜ[K] (1 : F)) by
          rw [tmul_mul_tmul, one_mul, mul_one], map_mul, Module.End.mul_apply, hv,
          ← Module.End.mul_apply, ← map_mul, tmul_mul_tmul, tmul_mul_tmul,
          one_mul, one_mul, mul_one, lmul'_apply_tmul, mul_comm b a]
    simpa only [diagonalProjector_mul, ← one_def, map_one, Module.End.one_apply]
      using h (diagonalProjector K F)

theorem diagonalProjector_mem_range_iff (v : V) :
    v ∈ LinearMap.range (f (diagonalProjector K F)) ↔
      ∀ a : F, f (a ⊗ₜ[K] 1) v = f (1 ⊗ₜ[K] a) v := by
  rw [← diagonalProjector_fixed_iff f v]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, diagonalProjector_idempotent.eq]
  · exact fun h => ⟨v, h⟩

end Langlands.CentralSimple
