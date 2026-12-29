import Langlands.FieldTheory.CoordinateZeros
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integer

/-! # Simultaneous forms over a rational function field -/

noncomputable section
namespace Langlands.FieldTheory
open Polynomial
open scoped Classical nonZeroDivisors

variable {ι σ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype τ]

/-- Evaluate the diagonal of a multilinear form given by its coefficients on
tuples of coordinate vectors. -/
def tensorForm {R : Type*} [CommRing R] (c : (ι → σ) → R) (x : σ → R) : R :=
  ∑ f, c f * ∏ i, x (f i)

namespace tensorForm

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (c : (ι → σ) → R) (x : σ → R) :
    g (tensorForm c x) = tensorForm (fun f => g (c f)) (fun i => g (x i)) := by
  simp [tensorForm]

theorem zero_value [Nonempty ι] {R : Type*} [CommRing R] (c : (ι → σ) → R) :
    tensorForm c 0 = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Finset.sum_eq_zero fun f _ => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_univ i) rfl)

variable {k : Type*} [Field k]

theorem degree_bound (c : (ι → σ) → k[X]) (x : σ → k[X]) {d n : ℕ}
    (hc : ∀ f, (c f).natDegree ≤ d) (hx : ∀ j, (x j).natDegree ≤ n) :
    (tensorForm c x).natDegree ≤ d + Fintype.card ι * n := by
  refine natDegree_sum_le_of_forall_le _ _ fun f _ => natDegree_mul_le.trans
    (Nat.add_le_add (hc f) ((natDegree_prod_le _ _).trans ?_))
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hx (f i))

private def substitute (n : ℕ) (c : (ι → σ) → k[X]) : Polynomial (MvPolynomial (σ × Fin n) k) :=
  tensorForm (fun f => (c f).map MvPolynomial.C)
    (fun i => ofFn n fun j => MvPolynomial.X (i, j))

private lemma coeff_substitute (n : ℕ) (c : (ι → σ) → k[X]) (x : σ × Fin n → k) (d : ℕ) :
    MvPolynomial.aeval x ((substitute n c).coeff d) =
      (tensorForm c (fun i => ofFn n fun j => x (i, j))).coeff d := by
  let g : MvPolynomial (σ × Fin n) k →+* k := (MvPolynomial.aeval x).toRingHom
  have hg : g.comp MvPolynomial.C = RingHom.id k := by
    ext a
    simp [g]
  have hv (i : σ) : (ofFn n fun j => MvPolynomial.X (i, j)).map g =
      ofFn n fun j => x (i, j) := by
    ext j
    rw [coeff_map]
    by_cases hj : j < n
    · simp [ofFn_coeff_eq_val_of_lt _ hj, g]
    · simp [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj)]
  change g ((substitute n c).coeff d) = _
  rw [← coeff_map]
  change (mapRingHom g (substitute n c)).coeff d = _
  rw [substitute, map_value]
  have hm (p : Polynomial (MvPolynomial (σ × Fin n) k)) : mapRingHom g p = p.map g := rfl
  simp only [hm, map_map, hg, map_id, hv]

/-- Polynomial coordinates of degree at most `n` suffice when the number of
unknown coefficients exceeds the bound on the number of equations. -/
theorem polynomial_zero [Nonempty ι] [IsAlgClosed k] (c : τ → (ι → σ) → k[X])
    (n d : ℕ) (hc : ∀ r f, (c r f).natDegree ≤ d)
    (hn : Fintype.card τ * (d + Fintype.card ι * n + 1) < Fintype.card σ * (n+1)) :
    ∃ y : σ → k[X], y ≠ 0 ∧ (∀ i, (y i).natDegree ≤ n) ∧ ∀ r, tensorForm (c r) y = 0 := by
  let m := d + Fintype.card ι * n + 1
  let p (a : τ × Fin m) := (substitute (n+1) (c a.1)).coeff a.2
  have hp : ∀ a, MvPolynomial.aeval (0 : σ × Fin (n+1) → k) (p a) = 0 := by
    intro a
    unfold p
    rw [coeff_substitute]
    simp [show (fun _ : Fin (n+1) => (0 : k)) = 0 from rfl,
      show (fun _ : σ => (0 : k[X])) = 0 from rfl, zero_value]
  obtain ⟨x, hx, he⟩ := exists_nonzero_common_zero p hp (by simpa [m] using hn)
  let y := fun i => ofFn (n+1) fun j => x (i, j)
  have hy (i : σ) : (y i).natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  refine ⟨y, ?_, hy, ?_⟩
  · intro e
    apply hx
    funext ⟨i, j⟩
    have hij := congrArg (fun z : σ → k[X] => (z i).coeff j.val) e
    simpa [y, ofFn_coeff_eq_val_of_lt _ j.isLt] using hij
  · intro r
    ext j
    rw [coeff_zero]
    by_cases hj : j < m
    · have hh := he (r, ⟨j, hj⟩)
      exact (coeff_substitute _ _ x j).symm.trans hh
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (Nat.lt_succ_of_le (degree_bound _ _ (hc r) hy)) (le_of_not_gt hj))

/-- Simultaneous forms of degree `card ι` in strictly more variables than
the sum of their degrees have a nontrivial zero over `k(X)`. -/
theorem rational_zero [Nonempty ι] [IsAlgClosed k] (c : τ → (ι → σ) → RatFunc k)
    (hc : Fintype.card τ * Fintype.card ι < Fintype.card σ) :
    ∃ y : σ → RatFunc k, y ≠ 0 ∧ ∀ r, tensorForm (c r) y = 0 := by
  let g := algebraMap k[X] (RatFunc k)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite k[X]⁰
    (fun t : τ × (ι → σ) => c t.1 t.2)
  have h (r : τ) (f : ι → σ) : ∃ a, g a = g b.val * c r f := by
    simpa [g, IsLocalization.IsInteger, Algebra.smul_def, Set.mem_range] using hb (r, f)
  choose a ha using h
  let d := Finset.univ.sup fun t : τ × (ι → σ) => (a t.1 t.2).natDegree
  have hd (r : τ) (f : ι → σ) : (a r f).natDegree ≤ d :=
    Finset.le_sup (f := fun t : τ × (ι → σ) => (a t.1 t.2).natDegree) (Finset.mem_univ (r, f))
  let n := Fintype.card τ * (d+1)
  have hn : Fintype.card τ * (d + Fintype.card ι * n + 1) < Fintype.card σ * (n+1) := by
    calc
      _ = (Fintype.card τ * Fintype.card ι + 1) * n := by unfold n; ring
      _ ≤ Fintype.card σ * n := Nat.mul_le_mul_right n hc
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (Nat.zero_lt_of_lt hc)
  obtain ⟨x, hx, _, he⟩ := polynomial_zero a n d hd hn
  have hg : Function.Injective g := IsFractionRing.injective _ _
  refine ⟨fun i => g (x i), fun e => hx (funext fun i => hg ((congrFun e i).trans (map_zero g).symm)), ?_⟩
  intro r
  have hh := congrArg g (he r)
  rw [map_value, map_zero] at hh
  apply (mul_eq_zero.mp (show g b.val * tensorForm (c r) (fun i => g (x i)) = 0 from ?_)).resolve_left
    (fun h0 => nonZeroDivisors.ne_zero b.property (hg (h0.trans (map_zero g).symm)))
  simpa [tensorForm, ha, Finset.mul_sum, mul_assoc] using hh

end tensorForm
end Langlands.FieldTheory
