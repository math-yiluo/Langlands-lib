import Langlands.Geometry.FormalGroup.CartierSeries
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Linarith

/-! # Constants, monomials and substitutions on the truncated series ring -/

noncomputable section
set_option autoImplicit false
open OrderDual
namespace Langlands.DieudonneCovectors.CartierSeries

universe u
variable {p : ℕ} {R : Type u} [CommRing R]

/-- A single term, killed when the exponent reaches the cut. -/
def monomial (q : ℚ) (hq : Allowed p q) (r : R) : C p R :=
  cut p R ⟨HahnSeries.single (toDual q) r, by
    intro i hi
    by_cases h : i = q
    · exact h.symm ▸ hq
    · exact (hi (HahnSeries.coeff_single_of_ne h)).elim⟩

theorem coeff_monomial (q : ℚ) (hq : Allowed p q) (r : R) (i : ℚ) :
    coeff (monomial q hq r) i = if i < p then (if i = q then r else 0) else 0 := by
  rw [monomial, coeff_cut]
  split
  · split
    · rename_i h; subst i; exact HahnSeries.coeff_single_same _ _
    · rename_i h; exact HahnSeries.coeff_single_of_ne h
  · rfl

theorem monomial_mul {q t : ℚ} (hq : Allowed p q) (ht : Allowed p t) (r s : R) :
    monomial q hq r * monomial t ht s = monomial (q+t) (hq.add ht) (r*s) := by
  unfold monomial
  rw [← map_mul]
  apply congrArg (cut p R)
  exact Subtype.ext HahnSeries.single_mul_single

/-- Embed constants at exponent zero. -/
def constant (p : ℕ) (R : Type u) [CommRing R] : R →+* C p R where
  toFun := monomial 0 (allowed_zero p)
  map_zero' := by ext q; simp [coeff_monomial]
  map_one' := rfl
  map_add' x y := by ext q; simp only [coeff_add, coeff_monomial]; split_ifs <;> simp
  map_mul' x y := by rw [monomial_mul]; simp

instance (p : ℕ) (R : Type u) [CommRing R] : Algebra R (C p R) := (constant p R).toAlgebra

variable [Fact p.Prime]

private lemma pos (p : ℕ) [Fact p.Prime] : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos

@[simp] theorem coeff_algebraMap (r : R) (q : ℚ) :
    coeff (algebraMap R (C p R) r) q = if q = 0 then r else 0 := by
  change coeff (monomial 0 (allowed_zero p) r) q = _
  rw [coeff_monomial]
  by_cases h : q = 0
  · subst q; rw [ite_eq_left (pos p)]
  · simp [h]

theorem algebraMap_injective (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    Function.Injective (algebraMap R (C p R)) := by
  intro a b h
  simpa using congrArg (fun x => coeff x 0) h

instance [CharP R p] : CharP (C p R) p :=
  charP_of_injective_algebraMap (algebraMap_injective p R) p

private def substFun (x : C p R) : C p R :=
  ofCoeff p (fun q => coeff x (q / p)) (by
    have hm : Monotone (fun i : OrderDual ℚ => toDual (ofDual i * (p : ℚ))) :=
      fun a b h => by
        change ofDual b * (p : ℚ) ≤ ofDual a * (p : ℚ)
        exact mul_le_mul_of_nonneg_right h (pos p).le
    apply ((support_pwo x).image_of_monotone hm).mono
    intro i hi
    exact ⟨toDual (ofDual i / p), hi, congrArg toDual (div_mul_cancel₀ _ (pos p).ne')⟩) (by
    intro q h
    obtain ⟨h₀, n, m, hm⟩ := allowed_of_ne h
    refine ⟨le_of_not_gt (fun h => (div_neg_of_neg_of_pos h (pos p)).not_ge h₀), n, m*p, ?_⟩
    push_cast
    rw [← hm, mul_right_comm, div_mul_cancel₀ _ (pos p).ne'])

private theorem coeff_substFun (x : C p R) (q : ℚ) :
    coeff (substFun x) q = if q < p then coeff x (q / p) else 0 := coeff_ofCoeff ..

private theorem substFun_mul (x y : C p R) : substFun (x * y) = substFun x * substFun y := by
  apply ext
  intro q
  rcases lt_or_ge q p with hq | hq
  · have h₁ : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hd : q / p < p := (div_lt_one (pos p)).mpr hq |>.trans h₁
    rw [coeff_substFun, ite_eq_left hq, coeff_mul _ _ hd, coeff_mul _ _ hq]
    symm
    apply finsum_eq_of_bijective (fun i : ℚ => i / p) (Equiv.divRight₀ _ (pos p).ne').bijective
    intro i
    rw [coeff_substFun, coeff_substFun, ← sub_div]
    by_cases hi : i < p
    · rw [ite_eq_left hi]
      by_cases hj : q-i < p
      · rw [ite_eq_left hj]
      · have hz : coeff x (i / p) = 0 := by
          by_contra hn
          exact (not_le_of_gt (div_neg_of_neg_of_pos (by linarith : i < 0) (pos p)))
            (allowed_of_ne hn).1
        rw [hz, zero_mul, zero_mul]
    · have hz : coeff y ((q-i) / p) = 0 := by
        by_contra hn
        exact (not_le_of_gt (div_neg_of_neg_of_pos (by linarith : q - i < 0) (pos p)))
          (allowed_of_ne hn).1
      rw [ite_eq_right hi, zero_mul, hz, mul_zero]
  · rw [coeff_of_ge _ hq, coeff_of_ge _ hq]

/-- Substitution of `X^p` for `X`, without applying Frobenius to coefficients. -/
def dilate (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] : C p R →ₐ[R] C p R where
  toFun := substFun
  map_zero' := by ext; simp [coeff_substFun]
  map_one' := by
    ext q
    simp only [coeff_substFun, coeff_one, coeff_one, div_eq_zero_iff, or_iff_left (pos p).ne']
    by_cases h : q = 0
    · subst q; rw [ite_eq_left (pos p)]
    · simp [h]
  map_add' x y := by ext; simp only [coeff_substFun, coeff_add]; split <;> simp
  map_mul' := substFun_mul
  commutes' r := by
    ext q
    simp only [coeff_substFun, coeff_algebraMap, coeff_algebraMap, div_eq_zero_iff,
      or_iff_left (pos p).ne']
    by_cases h : q = 0
    · subst q; rw [ite_eq_left (pos p)]
    · simp [h]

theorem coeff_dilate (x : C p R) (q : ℚ) :
    coeff (dilate p R x) q = if q < p then coeff x (q / p) else 0 := coeff_substFun x q

/-- A multiplicative system of weights on the allowed exponents. -/
structure Weight (p : ℕ) (R : Type u) [CommRing R] where
  val : ℚ → R
  zero : val 0 = 1
  add : ∀ {i j : ℚ}, Allowed p i → Allowed p j → val (i+j) = val i * val j

variable (w : Weight p R)

private def twist (x : C p R) : C p R :=
  ofCoeff p (fun q => w.val q * coeff x q) (by
    apply (support_pwo x).mono
    intro i hi h
    exact hi (mul_eq_zero_of_right _ h)) (fun _ h =>
      allowed_of_ne (fun he => h (mul_eq_zero_of_right _ he)))

omit [Fact p.Prime] in
private theorem coeff_twist (x : C p R) (q : ℚ) : coeff (twist w x) q = w.val q * coeff x q := by
  rw [twist, coeff_ofCoeff]
  split
  · rfl
  · rename_i h; rw [coeff_of_ge x (not_lt.mp h), mul_zero]

omit [Fact p.Prime] in
private theorem twist_mul (x y : C p R) : twist w (x*y) = twist w x * twist w y := by
  apply ext
  intro q
  rcases lt_or_ge q p with hq | hq
  · rw [coeff_twist, coeff_mul _ _ hq, coeff_mul _ _ hq, mul_finsum']
    · apply finsum_congr
      intro i
      rw [coeff_twist, coeff_twist]
      by_cases hi : coeff x i = 0
      · simp [hi]
      by_cases hj : coeff y (q-i) = 0
      · simp [hj]
      have hh := w.add (allowed_of_ne hi) (allowed_of_ne hj)
      rw [add_sub_cancel] at hh
      rw [hh]
      ring
    · apply (finite_pairs x y q).subset
      intro i hi
      exact ⟨fun h => hi (mul_eq_zero_of_left h _), fun h => hi (mul_eq_zero_of_right _ h)⟩
  · rw [coeff_of_ge _ hq, coeff_of_ge _ hq]

/-- Scale each term by a multiplicative function of its exponent. -/
def scale : C p R →ₐ[R] C p R where
  toFun := twist w
  map_zero' := by ext; simp [coeff_twist]
  map_one' := by ext q; by_cases h : q = 0 <;> simp [coeff_twist, h, w.zero]
  map_add' x y := by ext; simp [coeff_twist, mul_add]
  map_mul' := twist_mul w
  commutes' r := by ext q; by_cases h : q = 0 <;> simp [coeff_twist, h, w.zero]

@[simp] theorem coeff_scale (x : C p R) (q : ℚ) :
    coeff (scale w x) q = w.val q * coeff x q := coeff_twist w x q

section Roots

omit [Fact p.Prime]
variable (r : ℕ → R) (hr : ∀ i, r (i+1) ^ p = r i)

include hr in
private theorem root_pow (n i : ℕ) : r (n+i) ^ (p^i) = r n := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hr, ih]

private def exponentValue (p : ℕ) (r : ℕ → R) (q : ℚ) : R := by
  classical
  exact if h : Allowed p q then r (h.2.choose) ^ (h.2.choose_spec.choose) else 0

include hr in
private theorem exponentValue_eq {q : ℚ} (hq : 0 ≤ q) {n m : ℕ}
    (hm : q * (p : ℚ) ^ n = m) : exponentValue p r q = r n ^ m := by
  have h : Allowed p q := ⟨hq, n, m, hm⟩
  unfold exponentValue
  rw [dite_eq_left h]
  suffices ∀ i a : ℕ, q * (p : ℚ)^i = a → r i ^ a = r n ^ m from
    this _ _ h.2.choose_spec.choose_spec
  intro i a ht
  have he : p ^ n * a = p ^ i * m := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [← ht, ← hm]
    ring
  calc
    r i ^ a = r (i+n) ^ (p^n * a) := by rw [pow_mul, root_pow r hr]
    _ = r n ^ m := by rw [he, add_comm i n, pow_mul, root_pow r hr]

/-- A compatible family of roots assigns the weight `r n ^ m` to exponent `m / p^n`. -/
def Weight.ofRoots (p : ℕ) (r : ℕ → R) (hr : ∀ i, r (i+1) ^ p = r i) : Weight p R where
  val := exponentValue p r
  zero := by rw [exponentValue_eq r hr le_rfl (n := 0) (m := 0) (by simp), pow_zero]
  add := by
    intro a b ha hb
    obtain ⟨ha, i, m, hm⟩ := ha
    obtain ⟨hb, j, n, hn⟩ := hb
    have he : (a+b) * (p : ℚ)^(i+j) = ((p^j*m + p^i*n : ℕ) : ℚ) := by
      push_cast
      rw [← hm, ← hn, pow_add]
      ring
    rw [exponentValue_eq r hr (add_nonneg ha hb) he, exponentValue_eq r hr ha hm,
      exponentValue_eq r hr hb hn, pow_add, pow_mul, pow_mul, root_pow r hr,
      add_comm i j, root_pow r hr]

theorem Weight.ofRoots_val {q : ℚ} (hq : 0 ≤ q) {n m : ℕ} (hm : q * (p : ℚ)^n = m) :
    (Weight.ofRoots p r hr).val q = r n ^ m := exponentValue_eq r hr hq hm

end Roots

end Langlands.DieudonneCovectors.CartierSeries
