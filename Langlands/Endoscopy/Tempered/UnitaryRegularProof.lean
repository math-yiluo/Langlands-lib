import Langlands.Endoscopy.Tempered.UnitaryRegularStatement
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic

noncomputable section

namespace Langlands.Endoscopy.UnitaryRegular
open Shimura.KottwitzDual
open scoped _root_.Matrix
universe u v

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E] {n : ℕ}

private theorem entries (c : E ≃ₐ[F] E) (X : Matrix (Fin n) (Fin n) E) :
    InLie c X ↔ ∀ a b : Fin n,
      c (X b a) * (-1 : E) ^ b.val + (-1 : E) ^ a.val * X a.rev b.rev = 0 := by
  have he (a b : Fin n) :
      ((X.map c)ᵀ * signedAntidiagonal n E + signedAntidiagonal n E * X) a b.rev =
        c (X b a) * (-1 : E) ^ b.val + (-1 : E) ^ a.val * X a.rev b.rev := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      signedAntidiagonal, Fin.rev_injective.eq_iff, mul_ite, ite_mul, zero_mul, mul_zero]
    simp
  constructor
  · intro h a b
    rw [← he, show (X.map c)ᵀ * _ + _ * X = 0 from h]; rfl
  · intro h
    ext a b
    simpa using (he a b.rev).trans (h a b.rev)

private theorem coeff (c : E ≃ₐ[F] E) {X : Matrix (Fin (n+1)) (Fin (n+1)) E}
    (hx : InLie c X) (i : Fin n) :
    c (X i.castSucc i.succ) = X i.rev.castSucc i.rev.succ := by
  have h := (entries c X).mp hx i.succ i.castSucc
  rw [Fin.rev_succ, Fin.rev_castSucc, Fin.val_castSucc, Fin.val_succ, pow_succ] at h
  apply mul_right_cancel₀ (pow_ne_zero i.val (neg_ne_zero.mpr (one_ne_zero (α := E))))
  linear_combination h

private theorem upper_at (t : Fin n → E) (i j : Fin n) :
    upper t i.castSucc j.succ = if i = j then t i else 0 := by
  simp [upper, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]

private theorem upper_zero (t : Fin n → E) (i : Fin (n+1)) : upper t i 0 = 0 := by
  simp [upper, Matrix.sum_apply]

private theorem upper_last (t : Fin n → E) (j : Fin (n+1)) : upper t (Fin.last n) j = 0 := by
  simp [upper, Matrix.sum_apply]

private theorem lie_upper (c : E ≃ₐ[F] E) (t : Fin n → E) :
    InLie c (upper t) ↔ ∀ i, c (t i) = t i.rev := by
  constructor
  · intro h i
    simpa [upper_at] using coeff c h i
  · intro h
    rw [entries]
    intro a b
    cases a using Fin.cases with
    | zero => simp [upper_zero, upper_last]
    | succ i =>
      cases b using Fin.lastCases with
      | last => simp [upper_zero, upper_last]
      | cast j =>
        by_cases hij : j = i
        · subst j
          simp [upper_at, h, Fin.rev_succ, Fin.rev_castSucc, pow_succ, mul_comm]
        · simp [upper_at, Fin.rev_succ, Fin.rev_castSucc, hij, Ne.symm hij, Fin.rev_injective.eq_iff]

private theorem lie_transpose (c : E ≃ₐ[F] E) {X : Matrix (Fin n) (Fin n) E}
    (h : InLie c X) : InLie c Xᵀ := by
  rw [entries] at h ⊢
  intro a b
  simp only [Matrix.transpose_apply]
  have hsq (i : Fin n) : (-1 : E) ^ i.val * (-1 : E) ^ i.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  apply mul_right_cancel₀ (pow_ne_zero a.val (neg_ne_zero.mpr (one_ne_zero (α := E))))
  linear_combination (-1 : E) ^ b.val * h b a + X b.rev a.rev * hsq a - X b.rev a.rev * hsq b

private theorem opposite_pow (k : ℕ) (i j : Fin (n+1)) :
    (opposite n E ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    cases i using Fin.cases with
    | zero => simp [opposite, upper_zero]
    | succ i =>
      rw [Finset.sum_eq_single i.castSucc]
      · rw [ih]
        simp [opposite, upper_at, ← Nat.add_assoc]
      · intro l _ hl
        cases l using Fin.lastCases with
        | last => simp [opposite, upper_last]
        | cast l => simp [opposite, upper_at, show l ≠ i by simpa using hl]
      · simp

private theorem trace_opposite (X : Matrix (Fin (n+1)) (Fin (n+1)) E) :
    Matrix.trace (X * opposite n E) = ∑ i : Fin n, X i.castSucc i.succ := by
  simp [opposite, upper, Matrix.transpose_sum, Finset.mul_sum, Matrix.trace_sum,
    Matrix.trace_mul_single]

theorem unitaryRegular : UnitaryRegularStatement.{u,v} := by
  intro F E _ _ _ _ _ c hc n
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine ⟨lie_upper c, lie_transpose c ((lie_upper c _).mpr (fun i => map_one c)), ?_, ?_, ?_⟩
  · ext i j
    rw [opposite_pow, ite_eq_right (by omega)]; rfl
  · intro h
    have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) E => A (Fin.last n) 0) h
    simp [opposite_pow] at he
  · intro X hx
    have hs : c (∑ i : Fin n, X i.castSucc i.succ) = ∑ i : Fin n, X i.castSucc i.succ := by
      rw [map_sum]
      simp_rw [coeff c hx]
      exact Equiv.sum_comp Fin.revPerm (fun i => X i.castSucc i.succ)
    rw [trace_opposite, map_div₀, map_ofNat, GroupScheme.SU3Root.algebraMap_trace,
      ← GroupScheme.SU3Root.conjugation_unique F E c hc, hs, add_self_div_two]

end Langlands.Endoscopy.UnitaryRegular
