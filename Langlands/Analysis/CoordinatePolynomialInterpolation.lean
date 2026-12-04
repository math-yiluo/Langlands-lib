import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial interpolation in each coordinate of a product -/

noncomputable section

open Function

namespace Langlands.Analysis

private theorem eval_coordinatePolynomial {k ι : Type*} [Field k]
    (x : ι → k) (i : ι) (p : Polynomial k) :
    MvPolynomial.eval x (p.eval₂ MvPolynomial.C (MvPolynomial.X i)) = p.eval (x i) := by
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k :=
    RingHom.ext fun c => MvPolynomial.eval_C c
  rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X, Polynomial.eval₂_id]

/-- On a product of infinite subsets of a field, a function that is polynomial
of bounded degree in each coordinate agrees with a multivariate polynomial. -/
theorem exists_mvPolynomial_of_coordinate_polynomials {k : Type*} [Field k]
    {n : ℕ} (d : ℕ) (f : (Fin n → k) → k) (V : Fin n → Set k)
    (hV : ∀ i, (V i).Infinite)
    (hf : ∀ (x : Fin n → k), (∀ i, x i ∈ V i) → ∀ i,
      ∃ p : Polynomial k, p.natDegree ≤ d ∧ ∀ z ∈ V i, p.eval z = f (update x i z)) :
    ∃ Q : MvPolynomial (Fin n) k, ∀ x, (∀ i, x i ∈ V i) → MvPolynomial.eval x Q = f x := by
  classical
  induction n with
  | zero =>
      refine ⟨MvPolynomial.C (f Fin.elim0), fun x _ => ?_⟩
      rw [MvPolynomial.eval_C]
      exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
      obtain ⟨S, hSV, hS⟩ := (hV 0).exists_subset_card_eq (d + 1)
      have hslice (t : S) : ∃ P : MvPolynomial (Fin n) k,
          ∀ y : Fin n → k, (∀ i, y i ∈ V i.succ) →
            MvPolynomial.eval y P = f (Fin.cons (t : k) y) := by
        apply ih (fun y => f (Fin.cons (t : k) y)) (fun i => V i.succ) (fun i => hV i.succ)
        intro y hy i
        have hty (j : Fin (n + 1)) : (Fin.cons (t : k) y : Fin (n + 1) → k) j ∈ V j := by
          refine Fin.cases ?_ (fun j => ?_) j
          · simpa only [Fin.cons_zero] using hSV t.property
          · simpa only [Fin.cons_succ] using hy j
        obtain ⟨p, hp, he⟩ := hf _ hty i.succ
        refine ⟨p, hp, fun z hz => ?_⟩
        rw [Fin.cons_update]
        exact he z hz
      choose P hP using hslice
      let Q : MvPolynomial (Fin (n + 1)) k :=
        ∑ t ∈ S.attach, MvPolynomial.rename Fin.succ (P t) *
          (Lagrange.basis S id (t : k)).eval₂ MvPolynomial.C (MvPolynomial.X 0)
      refine ⟨Q, fun x hx => ?_⟩
      obtain ⟨p, hp, he⟩ := hf x hx 0
      have hp' : p.degree < (S.card : WithBot ℕ) := by
        rw [hS]
        exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
      have hu (t : k) : update x 0 t = Fin.cons t (Fin.tail x) := by
        calc
          update x 0 t = update (Fin.cons (x 0) (Fin.tail x)) 0 t :=
            congrArg (fun v => update v 0 t) (Fin.cons_self_tail x).symm
          _ = _ := Fin.update_cons_zero _ _ _
      calc
        MvPolynomial.eval x Q =
            ∑ t ∈ S.attach, f (Fin.cons (t : k) (Fin.tail x)) *
              (Lagrange.basis S id (t : k)).eval (x 0) := by
          simp only [Q, map_sum, map_mul, MvPolynomial.eval_rename, eval_coordinatePolynomial]
          exact Finset.sum_congr rfl fun t _ => by
            exact congrArg (fun r => r * (Lagrange.basis S id (t : k)).eval (x 0))
              (hP t (Fin.tail x) (fun i => hx i.succ))
        _ = ∑ t ∈ S.attach, p.eval (t : k) * (Lagrange.basis S id (t : k)).eval (x 0) := by
          exact Finset.sum_congr rfl fun t _ => by rw [he _ (hSV t.property), hu]
        _ = p.eval (x 0) := by
          rw [Finset.sum_attach S (fun y => p.eval y * (Lagrange.basis S id y).eval (x 0))]
          have hi := congrArg (fun q : Polynomial k => q.eval (x 0))
            (Lagrange.eq_interpolate (f := p) (injective_id.injOn : Set.InjOn id (S : Set k)) hp').symm
          simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, id_eq] using hi
        _ = f x := by simpa only [update_eq_self] using he (x 0) (hx 0)

end Langlands.Analysis
