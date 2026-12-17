import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! # The spectral polynomial and its incidence coordinates -/

noncomputable section
universe u v
open Polynomial

namespace Langlands.Ngo.Hitchin.Spectral

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {n : ℕ}

/-- Horner form of the monic polynomial with signed elementary symmetric coefficients. -/
def polynomial : (n : ℕ) → (Fin n → R) → R[X]
  | 0, _ => 1
  | n + 1, a => X * polynomial n (Fin.init a) - C ((-1)^n * a (Fin.last n))

theorem monic (a : Fin n → R) : (polynomial n a).Monic := by
  nontriviality R
  induction n with
  | zero => exact monic_one
  | succ n ih =>
    rw [polynomial]
    have h := ih (Fin.init a)
    apply (monic_X.mul h).sub_of_left
    apply degree_lt_degree
    rw [natDegree_C, natDegree_X_mul h.ne_zero]
    exact Nat.succ_pos _

theorem natDegree [Nontrivial R] (a : Fin n → R) : (polynomial n a).natDegree = n := by
  induction n with
  | zero => exact natDegree_one
  | succ n ih =>
    rw [polynomial, natDegree_sub_C, natDegree_X_mul (monic _).ne_zero, ih]

theorem eval_succ (a : Fin (n + 1) → R) (t : R) :
    (polynomial (n + 1) a).eval t =
      t * (polynomial n (Fin.init a)).eval t - (-1)^n * a (Fin.last n) := by
  rw [polynomial, eval_sub, eval_mul, eval_X, eval_C]

theorem eval_map (f : R →+* S) (a : Fin n → R) (t : R) :
    (polynomial n (f ∘ a)).eval (f t) = f ((polynomial n a).eval t) := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [eval_succ, eval_succ, show Fin.init (f ∘ a) = f ∘ Fin.init a from rfl, ih]
    simp

/-- The coefficient of index `i` has weight `i + 1`. -/
def weight (i : Fin n) : ℕ := i.val + 1

/-- Replace the last coefficient with a root of weight one. -/
def rootWeight : Fin (n + 1) → ℕ := Fin.snoc (weight (n := n)) 1

def scale (w : Fin n → ℕ) (r : R) (a : Fin n → R) : Fin n → R :=
  fun i => r ^ (w i) * a i

theorem eval_scale (r : R) (a : Fin n → R) (t : R) :
    (polynomial n (scale weight r a)).eval (r * t) = r^n * (polynomial n a).eval t := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [eval_succ, eval_succ, show Fin.init (scale weight r a) =
      scale weight r (Fin.init a) from rfl, ih]
    simp only [scale, weight, Fin.val_last, pow_succ r]
    ring

/-- The root coordinate is last in the tuple of incidence coordinates. -/
abbrev root (x : Fin (n + 1) → R) := x (Fin.last n)

/-- The first `n` coefficients and the root uniquely determine the last coefficient. -/
def coefficients (x : Fin (n + 1) → R) : Fin (n + 1) → R :=
  Fin.snoc (Fin.init x) ((-1)^n * (root x * (polynomial n (Fin.init x)).eval (root x)))

/-- Insert a proposed root at the end of the truncated coefficient tuple. -/
def insertRoot (a : Fin (n + 1) → R) (t : R) : Fin (n + 1) → R := Fin.snoc (Fin.init a) t

omit [CommRing R] in
theorem root_insert (a : Fin (n + 1) → R) (t : R) : root (insertRoot a t) = t :=
  Fin.snoc_last _ _

theorem insert_coefficients (x : Fin (n + 1) → R) :
    insertRoot (coefficients x) (root x) = x := by
  rw [insertRoot, coefficients, Fin.init_snoc, root, Fin.snoc_init_self]

private theorem sign_cancel (n : ℕ) (x : R) : (-1)^n * ((-1)^n * x) = x := by
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem eval_coefficients (x : Fin (n + 1) → R) :
    (polynomial (n + 1) (coefficients x)).eval (root x) = 0 := by
  rw [eval_succ, coefficients, Fin.init_snoc, Fin.snoc_last, sign_cancel, sub_self]

theorem coefficients_insert {a : Fin (n + 1) → R} {t : R}
    (h : (polynomial (n + 1) a).eval t = 0) : coefficients (insertRoot a t) = a := by
  rw [eval_succ, sub_eq_zero] at h
  rw [coefficients, root_insert, insertRoot, Fin.init_snoc, h, sign_cancel, Fin.snoc_init_self]

/-- The affine incidence space represents a polynomial together with a chosen root. -/
def incidenceEquiv (n : ℕ) (R : Type u) [CommRing R] :
    (Fin (n + 1) → R) ≃ {p : (Fin (n + 1) → R) × R //
      (polynomial (n + 1) p.1).eval p.2 = 0} where
  toFun x := ⟨(coefficients x, root x), eval_coefficients x⟩
  invFun p := insertRoot p.val.1 p.val.2
  left_inv := insert_coefficients
  right_inv p := Subtype.ext (Prod.ext (coefficients_insert p.property) (root_insert _ _))

theorem coefficients_map (f : R →+* S) (x : Fin (n + 1) → R) :
    coefficients (f ∘ x) = f ∘ coefficients x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coefficients, Fin.snoc_last, Function.comp_apply, root,
      show Fin.init (f ∘ x) = f ∘ Fin.init x from rfl, eval_map]
    simp
  · simp only [coefficients, Fin.snoc_castSucc, Function.comp_apply]
    rfl

theorem root_scale (r : R) (x : Fin (n + 1) → R) :
    root (scale rootWeight r x) = r * root x := by
  simp only [root, scale, rootWeight, Fin.snoc_last, pow_one]

theorem coefficients_scale (r : R) (x : Fin (n + 1) → R) :
    coefficients (scale rootWeight r x) = scale weight r (coefficients x) := by
  have h : Fin.init (scale rootWeight r x) = scale weight r (Fin.init x) := by
    funext i
    simp only [Fin.init, scale, rootWeight, Fin.snoc_castSucc]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coefficients, h, root_scale, eval_scale, Fin.snoc_last]
    simp only [scale, weight, Fin.val_last, pow_succ r, Fin.snoc_last]
    ring
  · simp only [coefficients, Fin.snoc_castSucc, h, scale, weight, Fin.val_castSucc]

end Langlands.Ngo.Hitchin.Spectral
