import Langlands.Algebra.ArtinHasseWittProduct
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Expand

/-! # Artin–Hasse products of constant Witt vectors -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries
open WittVector (teichmuller verschiebung)

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  (a : ℤ_[p] →+* R)

/-- The Witt vector with every coordinate equal to `x`. -/
def repeated (p : ℕ) (x : R) : WittVector p R := WittVector.mk p fun _ => x

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem repeated_coeff (x : R) (n : ℕ) : (repeated p x).coeff n = x := rfl

private theorem repeated_split (x : R) :
    repeated p x = teichmuller p x + verschiebung (repeated p x) := by
  have hd (n : ℕ) : (teichmuller p x).coeff n = 0 ∨
      (verschiebung (repeated p x)).coeff n = 0 := by
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl (WittVector.teichmuller_coeff_pos p x (n+1) (by omega))
  ext i
  rw [WittVector.coeff_add_of_disjoint i _ _ hd]
  cases i with
  | zero => simp
  | succ i => rw [WittVector.teichmuller_coeff_pos p x (i+1) (by omega), zero_add]; rfl

@[simp] theorem piece_zero (d : ℕ) : piece a 0 d = 1 := by
  unfold piece
  split
  · rfl
  rw [rescale_zero_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, series_constant, map_one, map_one, map_one]

private theorem wittProduct_teichmuller (x : R) (m : ℕ) :
    wittProduct a (teichmuller p x) m = piece a x 1 := by
  unfold wittProduct
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  intro i _ hi
  rw [WittVector.teichmuller_coeff_pos p x i (Nat.pos_of_ne_zero hi), piece_zero]

private theorem wittProduct_init (x : WittVector p R) (m N : ℕ) (h : N ≤ m) :
    wittProduct a (WittVector.init (N+1) x) m = wittProduct a x N := by
  unfold wittProduct
  rw [← Finset.prod_subset (Finset.range_mono (Nat.succ_le_succ h))]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [WittVector.coeff_mk, WittVector.init, WittVector.select, ite_eq_left (Finset.mem_range.mp hi)]
  intro i _ hi
  simp only [WittVector.coeff_mk, piece_zero, WittVector.init, WittVector.select, ite_eq_right (mt Finset.mem_range.mpr hi)]

private theorem coeff_three (x y : R) (v : WittVector p R) (m n : ℕ) (h : n ≤ m) :
    coeff n (wittProduct a (teichmuller p x + (teichmuller p y + v)) m) =
    coeff n (piece a x 1 * (piece a y 1 * wittProduct a v m)) := by
  rw [coeff_wittProduct_add _ _ _ _ _ h, wittProduct_teichmuller, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have he := Finset.mem_antidiagonal.mp hij
  rw [coeff_wittProduct_add _ _ _ _ _ (by omega), wittProduct_teichmuller]

/-- Stabilization of the sum makes the identity exact at a finite index. -/
theorem wittProduct_repeated_add (x y : R) (N : ℕ)
    (h : ∀ i ≥ N, (repeated p x + repeated p y).coeff (i+1) =
      (repeated p x + repeated p y).coeff i) :
    wittProduct a (repeated p x + repeated p y) N = piece a x 1 * (piece a y 1 *
      wittProduct a (verschiebung (repeated p x + repeated p y)) N) := by
  let w := repeated p x + repeated p y
  have hw : w = teichmuller p x + (teichmuller p y + verschiebung w) := by
    unfold w
    rw [map_add, ← add_assoc, ← add_add_add_comm, ← repeated_split, ← repeated_split]
  have ht : WittVector.tail (N+1) w = WittVector.tail (N+1) (verschiebung w) := by
    ext i
    simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
    split
    · cases i with
      | zero => omega
      | succ i => exact h i (by omega)
    · rfl
  have hi : WittVector.init (N+1) w = teichmuller p x +
      (teichmuller p y + WittVector.init (N+1) (verschiebung w)) := by
    apply add_right_cancel (b := WittVector.tail (N+1) w)
    rw [WittVector.init_add_tail, ht, add_assoc, add_assoc, WittVector.init_add_tail]
    exact hw
  ext n
  have hn := coeff_three a x y (WittVector.init (N+1) (verschiebung w)) (max n N) n
    (le_max_left _ _)
  rw [← hi, wittProduct_init a _ _ _ (le_max_right _ _),
    wittProduct_init a _ _ _ (le_max_right _ _)] at hn
  exact hn

private def scaled (x : R) : Polynomial R :=
  trunc (nilpotencyClass x) (rescale x (PowerSeries.map a (series p)))

private theorem coe_scaled {x : R} (hx : IsNilpotent x) :
    (scaled a x : R⟦X⟧) = rescale x (PowerSeries.map a (series p)) := by
  ext n
  rw [Polynomial.coeff_coe, scaled, coeff_trunc]
  split
  · rfl
  · rename_i h
    rw [coeff_rescale, pow_eq_zero_of_le (le_of_not_gt h) (pow_nilpotencyClass hx), zero_mul]

/-- The Artin–Hasse exponential evaluated on a nilpotent input. -/
def value (x : R) : R := (scaled a x).eval 1

private theorem scaled_eq {x : R} {n : ℕ} (hx : x^n = 0) :
    scaled a x = trunc n (rescale x (PowerSeries.map a (series p))) := by
  ext i
  rw [← Polynomial.coeff_coe, coe_scaled a (show IsNilpotent x from ⟨n,hx⟩), coeff_trunc]
  split
  · rfl
  · rename_i h
    rw [coeff_rescale, pow_eq_zero_of_le (le_of_not_gt h) hx, zero_mul]

theorem value_eq_sum {x : R} {n : ℕ} (hx : x^n = 0) :
    value a x = ∑ i ∈ Finset.range n, x^i * a (coeff i (series p)) := by
  rw [value, scaled_eq a hx, Polynomial.eval, eval₂_trunc_eq_sum_range]
  simp [coeff_map]

@[simp] theorem value_zero : value a 0 = 1 := by
  rw [value_eq_sum a (show (0:R)^1 = 0 by simp)]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem map_value (b : R →+* S) {x : R} (hx : IsNilpotent x) :
    b (value a x) = value (b.comp a) (b x) := by
  obtain ⟨n,h⟩ := hx
  rw [value_eq_sum a h, value_eq_sum _ (show b x ^ n = 0 by rw [← map_pow, h, map_zero])]
  simp [map_sum]

theorem value_sub_one_nil {x : R} (hx : IsNilpotent x) : IsNilpotent (value a x - 1) := by
  let b := Ideal.Quotient.mk (nilradical R)
  change value a x - 1 ∈ nilradical R
  apply (Ideal.Quotient.eq_zero_iff_mem (I := nilradical R)).mp
  change b _ = 0
  have hb : b x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sub, map_value a b hx, hb, value_zero, map_one, sub_self]

theorem value_unit {x : R} (hx : IsNilpotent x) : IsUnit (value a x) := by
  simpa only [sub_add_cancel] using (value_sub_one_nil a hx).isUnit_add_one

private def factorPoly (x : R) (i : ℕ) := Polynomial.expand R (p^i) (scaled a x)

private theorem factorPoly_coe {x : R} (hx : IsNilpotent x) (i : ℕ) :
    (factorPoly a x i : R⟦X⟧) = piece a x (p^i) := by
  have hd := pow_pos (Fact.out : Nat.Prime p).pos i
  ext n
  rw [Polynomial.coeff_coe, factorPoly, Polynomial.coeff_expand hd,
    ← Polynomial.coeff_coe, coe_scaled a hx, piece, dite_eq_right hd.ne', coeff_expand]

private theorem factorPoly_eval (x : R) (i : ℕ) :
    Polynomial.eval 1 (factorPoly a x i) = value a x := by
  simp [factorPoly, Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp, value]

private def polyProduct (w : WittVector p R) (N : ℕ) :=
  ∏ i ∈ Finset.range (N+1), factorPoly a (w.coeff i) i

private theorem polyProduct_coe (w : WittVector p R) (h : ∀ i, IsNilpotent (w.coeff i)) (N : ℕ) :
    (polyProduct a w N : R⟦X⟧) = wittProduct a w N := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, polyProduct, map_prod]
  exact Finset.prod_congr rfl fun i _ => factorPoly_coe a (h i) i

private theorem polyProduct_eval (w : WittVector p R) (N : ℕ) :
    Polynomial.eval 1 (polyProduct a w N) = ∏ i ∈ Finset.range (N+1), value a (w.coeff i) := by
  rw [polyProduct, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ => factorPoly_eval a _ _

theorem repeated_add_nil {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y) (i : ℕ) :
    IsNilpotent ((repeated p x + repeated p y).coeff i) := by
  let b := Ideal.Quotient.mk (nilradical R)
  have he {t : R} (ht : IsNilpotent t) : WittVector.map b (repeated p t) = 0 := by
    ext j
    rw [WittVector.map_coeff, WittVector.zero_coeff, repeated_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  apply (Ideal.Quotient.eq_zero_iff_mem (I := nilradical R)).mp
  change b _ = 0
  rw [← WittVector.map_coeff, map_add, he hx, he hy, zero_add, WittVector.zero_coeff]

/-- The stabilized coordinate of the Witt sum of two constant sequences
of nilpotents maps to the product of their Artin–Hasse values. -/
theorem value_repeated_add {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y) (N : ℕ)
    (h : ∀ i ≥ N, (repeated p x + repeated p y).coeff (i+1) =
      (repeated p x + repeated p y).coeff i) :
    value a ((repeated p x + repeated p y).coeff N) = value a x * value a y := by
  let w := repeated p x + repeated p y
  have hw : ∀ i, IsNilpotent (w.coeff i) := repeated_add_nil hx hy
  have hv : ∀ i, IsNilpotent ((verschiebung w).coeff i) := by
    rintro (_|i)
    · exact ⟨1, by simp⟩
    · exact hw i
  have he : polyProduct a w N = factorPoly a x 0 * (factorPoly a y 0 *
      polyProduct a (verschiebung w) N) := by
    apply Polynomial.coe_injective (R := R)
    rw [Polynomial.coe_mul, Polynomial.coe_mul, polyProduct_coe a w hw,
      polyProduct_coe a _ hv, factorPoly_coe a hx, factorPoly_coe a hy, pow_zero]
    exact wittProduct_repeated_add a x y N h
  have he' := congrArg (Polynomial.eval 1) he
  rw [Polynomial.eval_mul, Polynomial.eval_mul, factorPoly_eval, factorPoly_eval,
    polyProduct_eval, polyProduct_eval, Finset.prod_range_succ,
    Finset.prod_range_succ' (fun i => value a ((verschiebung w).coeff i)),
    WittVector.verschiebung_coeff_zero, value_zero, mul_one] at he'
  simp only [WittVector.verschiebung_coeff_add_one] at he'
  rw [← mul_assoc, mul_comm (value a x * _)] at he'
  have hu : IsUnit (∏ i ∈ Finset.range N, value a (w.coeff i)) :=
    IsUnit.prod_iff.mpr fun i _ => value_unit a (hw i)
  exact hu.mul_left_cancel he'

end Langlands.ArtinHasse
