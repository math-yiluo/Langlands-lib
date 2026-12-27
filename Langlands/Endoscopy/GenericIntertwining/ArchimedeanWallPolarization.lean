import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-! # Polarized powers of two rows with scalar minors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Polynomial

variable {A V : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]

private theorem derivative_mem (W : Submodule ℂ A) (P : A[X])
    (h : ∀ t : ℂ, P.eval (algebraMap ℂ A t) ∈ W) : P.derivative.eval 0 ∈ W := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp only [zero_add, Nat.cast_zero, mul_one]
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro L hL
  let n := P.natDegree + 2
  let Q : ℂ[X] := ∑ i ∈ Finset.range n, C (L (P.coeff i)) * X ^ i
  have hQ : Q = 0 := by
    apply Polynomial.funext
    intro t
    have he := (W.mem_dualAnnihilator L).mp hL _ (h t)
    rw [eval_eq_sum_range' (by unfold n; omega : P.natDegree < n), map_sum] at he
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    rw [← map_pow, mul_comm (P.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have he := congrArg (fun P : ℂ[X] => P.coeff 1) hQ
  have hn : 1 < n := by unfold n; omega
  simpa [Q, finsetSum_coeff, coeff_C_mul_X_pow, hn] using he

/-- The linear span of products of row powers evaluated on a common column. -/
def polarized (a b : V →ₗ[ℂ] A) : Submodule ℂ A :=
  Submodule.span ℂ {f | ∃ (v : V) (p q : ℕ), f = a v ^ p * b v ^ q}

theorem mem_polarized (a b : V →ₗ[ℂ] A) (v : V) (p q : ℕ) :
    a v ^ p * b v ^ q ∈ polarized a b := Submodule.subset_span ⟨v, p, q, rfl⟩

private theorem linear_term (a b : V →ₗ[ℂ] A) (v w : V) (p q : ℕ) :
    ((p : A) + 1) * a v ^ p * a w * b v ^ q +
      a v ^ (p+1) * (q * b v ^ (q-1) * b w) ∈ polarized a b := by
  let P (f : V →ₗ[ℂ] A) : A[X] := C (f v) + X * C (f w)
  have eval (f : V →ₗ[ℂ] A) (t : ℂ) :
      (P f).eval (algebraMap ℂ A t) = f (v + t • w) := by
    simp [P, Algebra.smul_def]
    exact mul_comm _ _
  have he := derivative_mem (polarized a b) (P a ^ (p+1) * P b ^ q) (by
    intro t
    rw [eval_mul, eval_pow, eval_pow, eval, eval]
    exact mem_polarized _ _ _ _ _)
  simpa [derivative_mul, derivative_pow, P] using he

private theorem mul_pow_mem (a b : V →ₗ[ℂ] A)
    (h : ∀ v w, ∃ c : ℂ, a v * b w - a w * b v = algebraMap ℂ A c)
    (v w : V) (p q : ℕ) : a w * (a v ^ p * b v ^ q) ∈ polarized a b := by
  obtain ⟨c, hc⟩ := h v w
  have he := (polarized a b).sub_mem (linear_term a b v w p q)
    ((polarized a b).smul_mem ((q : ℂ) * c) (mem_polarized a b v p (q-1)))
  have hne : (p : ℂ) + 1 + q ≠ 0 := by
    exact_mod_cast (by omega : p + 1 + q ≠ 0)
  apply ((polarized a b).smul_mem_iff hne).mp
  convert he using 1
  simp only [Algebra.smul_def, map_mul, map_add, map_one, map_natCast, ← hc]
  cases q <;> simp only [Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel] <;> ring

private theorem mul_mem_polarized (a b : V →ₗ[ℂ] A)
    (h : ∀ v w, ∃ c : ℂ, a v * b w - a w * b v = algebraMap ℂ A c)
    (w : V) {x : A} (hx : x ∈ polarized a b) : a w * x ∈ polarized a b := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,p,q,rfl⟩ := hx
    exact mul_pow_mem a b h v w p q
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact (polarized a b).add_mem hx hy
  | smul t x _ hx => rw [mul_smul_comm]; exact (polarized a b).smul_mem t hx

private theorem polarized_comm (a b : V →ₗ[ℂ] A) : polarized a b = polarized b a := by
  suffices ∀ f g : V →ₗ[ℂ] A, polarized f g ≤ polarized g f from le_antisymm (this a b) (this b a)
  intro f g
  apply Submodule.span_le.mpr
  rintro _ ⟨v,p,q,rfl⟩
  rw [mul_comm]
  exact mem_polarized _ _ _ _ _

/-- Scalar two-by-two minors reduce all polynomial expressions in the rows to polarized powers. -/
theorem adjoin_le_polarized (a b : V →ₗ[ℂ] A)
    (h : ∀ v w, ∃ c : ℂ, a v * b w - a w * b v = algebraMap ℂ A c) :
    (Algebra.adjoin ℂ (Set.range a ∪ Set.range b)).toSubmodule ≤ polarized a b := by
  have h' : ∀ v w, ∃ c : ℂ, b v * a w - b w * a v = algebraMap ℂ A c := by
    intro v w
    simpa only [mul_comm] using h w v
  intro f hf
  have aux : ∀ x ∈ polarized a b, f * x ∈ polarized a b := by
    change f ∈ Algebra.adjoin ℂ _ at hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      rintro x hx
      rcases hy with ⟨w,rfl⟩ | ⟨w,rfl⟩
      · exact mul_mem_polarized a b h w hx
      · rw [polarized_comm] at hx ⊢
        exact mul_mem_polarized b a h' w hx
    | algebraMap t => intro x hx; rw [← Algebra.smul_def]; exact (polarized a b).smul_mem t hx
    | add f g _ _ hf hg =>
      intro x hx
      rw [add_mul]
      exact (polarized a b).add_mem (hf x hx) (hg x hx)
    | mul f g _ _ hf hg => intro x hx; rw [mul_assoc]; exact hf _ (hg _ hx)
  have hone : (1 : A) ∈ polarized a b := by simpa using mem_polarized a b 0 0 0
  simpa using aux 1 hone

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
