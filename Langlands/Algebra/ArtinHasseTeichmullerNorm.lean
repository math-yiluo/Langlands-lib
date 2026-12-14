import Langlands.Algebra.ArtinHasseConstant
import Batteries.Tactic.OpenPrivate

/-! # Single Artin–Hasse factors and Teichmüller relations -/

noncomputable section

namespace Langlands.ArtinHasse
open PowerSeries
open WittVector (teichmuller)
open private coeff_piece_sub from Langlands.Algebra.ArtinHasseProjection
open private wittProduct_teichmuller factorPoly factorPoly_coe factorPoly_eval from
  Langlands.Algebra.ArtinHasseConstant

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (a : ℤ_[p] →+* R)
  {ι : Type*}

private theorem approx_piece (x : R) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    approx a (piece a x d) n = if d ≤ n then piece a x d else 1 := by
  induction n with
  | zero => simp [approx, hd]
  | succ n ih =>
    rw [approx, ih]
    by_cases h : d ≤ n
    · rw [ite_eq_left h, ite_eq_left (by omega), sub_self, piece_zero, mul_one]
    rw [ite_eq_right h, ← map_sub, coeff_piece_sub a x hd (by omega), one_mul]
    split
    · rename_i he
      rw [ite_eq_left (by omega), he]
    · rename_i he
      rw [ite_eq_right (by omega), piece_zero]

/-- The factor indexed by `d` has only its own Artin–Hasse coordinate. -/
theorem coord_piece (x : R) {d : ℕ} (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) :
    coord a (piece a x d) n = if n = d then x else 0 := by
  rw [coord, approx_piece a x hd]
  by_cases h : d ≤ n-1
  · rw [ite_eq_left h, sub_self, ite_eq_right (by omega)]
  rw [ite_eq_right h, ← map_sub, coeff_piece_sub a x hd (by omega)]

/-- A finite family whose Teichmüller representatives sum to zero. -/
def TeichmullerRelation (p : ℕ) [Fact p.Prime] (s : Finset ι) (x : ι → R) : Prop :=
  ∑ i ∈ s, teichmuller p (x i) = 0

private theorem coeff_prod_piece (s : Finset ι) (x : ι → R) (m n : ℕ) (hn : n ≤ m) :
    coeff n (wittProduct a (∑ i ∈ s, teichmuller p (x i)) m) =
      coeff n (∏ i ∈ s, piece a (x i) 1) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [wittProduct]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, coeff_wittProduct_add _ _ _ _ _ hn,
      wittProduct_teichmuller, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have he := Finset.mem_antidiagonal.mp hij
    rw [ih _ (by omega)]

theorem TeichmullerRelation.prod_piece {s : Finset ι} {x : ι → R}
    (h : TeichmullerRelation p s x) : ∏ i ∈ s, piece a (x i) 1 = 1 := by
  ext n
  rw [← coeff_prod_piece a s x n n le_rfl, show ∑ i ∈ s, teichmuller p (x i) = 0 from h]
  simp [wittProduct]

/-- A vanishing sum of Teichmüller representatives gives a trivial product
of Artin–Hasse values on nilpotent arguments. -/
theorem TeichmullerRelation.prod_value {s : Finset ι} {x : ι → R}
    (h : TeichmullerRelation p s x) (hx : ∀ i ∈ s, IsNilpotent (x i)) :
    ∏ i ∈ s, value a (x i) = 1 := by
  have he : ∏ i ∈ s, factorPoly a (x i) 0 = 1 := by
    apply Polynomial.coe_injective (R := R)
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, Polynomial.coe_one]
    refine Eq.trans (Finset.prod_congr rfl fun i hi => factorPoly_coe a (hx i hi) 0) ?_
    simpa using h.prod_piece a
  simpa only [Polynomial.eval_prod, factorPoly_eval, Polynomial.eval_one] using
    congrArg (Polynomial.eval (1:R)) he

/-- The relation survives mapping its coefficients and scaling the arguments. -/
theorem TeichmullerRelation.map_mul {S : Type*} [CommRing S] {s : Finset ι} {x : ι → R}
    (h : TeichmullerRelation p s x) (f : R →+* S) (t : S) :
    TeichmullerRelation p s (fun i => f (x i) * t) := by
  unfold TeichmullerRelation at *
  simp only [_root_.map_mul, ← Finset.sum_mul]
  have he := congrArg (WittVector.map (p := p) f) h
  rw [map_sum, map_zero] at he
  simp only [WittVector.map_teichmuller] at he
  rw [he, zero_mul]

end Langlands.ArtinHasse
