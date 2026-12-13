import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-! # Truncated series with rational exponents for Cartier duality -/

noncomputable section
set_option autoImplicit false
open OrderDual
namespace Langlands.DieudonneCovectors.CartierSeries

universe u v
variable (p : ℕ) (R : Type u) [CommRing R]

/-- For positive `p`, the nonnegative part of `ℤ[1/p]`. -/
def Allowed (p : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ ∃ n m : ℕ, q * (p : ℚ) ^ n = m

theorem allowed_zero : Allowed p 0 := ⟨le_rfl, 0, 0, by simp⟩

theorem Allowed.add {p : ℕ} {a b : ℚ} (ha : Allowed p a) (hb : Allowed p b) :
    Allowed p (a + b) := by
  obtain ⟨ha, i, m, hm⟩ := ha
  obtain ⟨hb, j, n, hn⟩ := hb
  refine ⟨add_nonneg ha hb, i + j, m * p ^ j + n * p ^ i, ?_⟩
  push_cast
  rw [← hm, ← hn, pow_add]
  ring

local notation "H" => HahnSeries (OrderDual ℚ) R

private theorem factor {x y : H} {q : ℚ} (h : (x * y).coeff (toDual q) ≠ 0) :
    ∃ a b : ℚ, x.coeff (toDual a) ≠ 0 ∧ y.coeff (toDual b) ≠ 0 ∧ a + b = q := by
  rw [HahnSeries.coeff_mul] at h
  obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hi
  exact ⟨ofDual i.1, ofDual i.2, hi⟩

/-- Series with nonnegative exponents of denominator dividing some power of `p`. -/
def series : Subring H where
  carrier := {x | ∀ q : ℚ, x.coeff (toDual q) ≠ 0 → Allowed p q}
  zero_mem' := by intro q h; exact (h rfl).elim
  one_mem' := by
    intro q h
    by_cases hq : q = 0
    · subst q; exact allowed_zero p
    · exact (h (HahnSeries.coeff_single_of_ne hq)).elim
  add_mem' := by
    intro x y hx hy q h
    by_cases hxq : x.coeff (toDual q) = 0
    · apply hy q
      simpa only [HahnSeries.coeff_add, hxq, zero_add] using h
    exact hx q hxq
  neg_mem' := by
    intro x hx q h
    apply hx q
    simpa only [HahnSeries.coeff_neg, ne_eq, neg_eq_zero] using h
  mul_mem' := by
    intro x y hx hy q h
    obtain ⟨a, b, ha, hb, rfl⟩ := factor R h
    exact (hx a ha).add (hy b hb)

/-- Terms at and beyond the cut. -/
def tailIdeal : Ideal (series p R) where
  carrier := {x | ∀ q : ℚ, q < p → x.val.coeff (toDual q) = 0}
  zero_mem' := by intro q _; rfl
  add_mem' := by
    intro x y hx hy q hq
    change (x.val + y.val).coeff (toDual q) = 0
    rw [HahnSeries.coeff_add, hx q hq, hy q hq, add_zero]
  smul_mem' := by
    intro x y hy q hq
    change (x.val * y.val).coeff (toDual q) = 0
    by_contra h
    obtain ⟨a, b, ha, hb, rfl⟩ := factor R h
    exact hb (hy b (lt_of_le_of_lt (le_add_of_nonneg_left (x.property a ha).1) hq))

/-- Hahn series in nonnegative `p`-power fractions, cut off at exponent `p`.
Their support is well ordered in the reverse order. -/
def C := (series p R) ⧸ tailIdeal p R
  deriving CommRing

/-- Pass to exponents strictly less than `p`. -/
def cut : series p R →+* C p R := Ideal.Quotient.mk _

theorem cut_surjective : Function.Surjective (cut p R) := Ideal.Quotient.mk_surjective

variable {p R}

/-- Coefficients are extended by zero past the cut. -/
def coeff (x : C p R) (q : ℚ) : R :=
  if h : q < p then Quotient.liftOn' x (fun y : series p R => y.val.coeff (toDual q))
    (by
      intro a b hab
      have hm : a - b ∈ tailIdeal p R := Ideal.Quotient.eq.mp (Quotient.sound' hab)
      have hz := hm q h
      change (a.val - b.val).coeff (toDual q) = 0 at hz
      rwa [HahnSeries.coeff_sub, sub_eq_zero] at hz)
  else 0

theorem coeff_cut (x : series p R) (q : ℚ) : coeff (cut p R x) q =
    if q < p then x.val.coeff (toDual q) else 0 := by
  unfold coeff
  split <;> rfl

theorem coeff_of_ge (x : C p R) {q : ℚ} (hq : p ≤ q) : coeff x q = 0 := by
  simp [coeff, not_lt.mpr hq]

theorem allowed_of_ne {x : C p R} {q : ℚ} (h : coeff x q ≠ 0) : Allowed p q := by
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  rw [coeff_cut] at h
  split at h
  · exact a.property q h
  · contradiction

@[ext] theorem ext {x y : C p R} (h : ∀ q, coeff x q = coeff y q) : x = y := by
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  obtain ⟨b, rfl⟩ := cut_surjective p R y
  apply Ideal.Quotient.eq.mpr
  intro q hq
  change (a.val - b.val).coeff (toDual q) = 0
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  simpa only [coeff_cut, ite_eq_left hq] using h q

@[simp] theorem coeff_zero (q : ℚ) : coeff (0 : C p R) q = 0 := by
  rw [← map_zero (cut p R), coeff_cut]
  split <;> rfl

@[simp] theorem coeff_one [Fact p.Prime] (q : ℚ) :
    coeff (1 : C p R) q = if q = 0 then 1 else 0 := by
  rw [← map_one (cut p R), coeff_cut]
  by_cases h : q = 0
  · subst q
    have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [ite_eq_left hp, ite_eq_left rfl]
    exact HahnSeries.coeff_single_same _ _
  · rw [ite_eq_right h]
    split
    · exact HahnSeries.coeff_single_of_ne h
    · rfl

@[simp] theorem coeff_add (x y : C p R) (q : ℚ) :
    coeff (x + y) q = coeff x q + coeff y q := by
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  obtain ⟨b, rfl⟩ := cut_surjective p R y
  rw [← map_add, coeff_cut, coeff_cut, coeff_cut]
  split
  · rfl
  · exact (add_zero _).symm

theorem coeff_mul (x y : C p R) {q : ℚ} (hq : q < p) :
    coeff (x * y) q = ∑ᶠ i : ℚ, coeff x i * coeff y (q - i) := by
  classical
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  obtain ⟨b, rfl⟩ := cut_surjective p R y
  let s := Finset.antidiagonal a.val.isPWO_support b.val.isPWO_support (toDual q)
  let π := fun i : OrderDual ℚ × OrderDual ℚ => ofDual i.1
  have hs (i : OrderDual ℚ × OrderDual ℚ) : i ∈ s ↔
      a.val.coeff i.1 ≠ 0 ∧ b.val.coeff i.2 ≠ 0 ∧ ofDual i.1 + ofDual i.2 = q :=
    Finset.mem_antidiagonal
  have he (i) (hi : i ∈ s) : q - π i = ofDual i.2 :=
    sub_eq_iff_eq_add'.mpr (hs i |>.mp hi).2.2.symm
  rw [finsum_eq_sum_of_support_subset _ (s := s.image π) ?_]
  · rw [← map_mul, coeff_cut, ite_eq_left hq]
    change (a.val * b.val).coeff (toDual q) = _
    rw [HahnSeries.coeff_mul, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha, hb, hab⟩ := (hs i).mp hi
      have hlt : ofDual i.1 + ofDual i.2 < p := hab.trans_lt hq
      have hi₁ := lt_of_le_of_lt (le_add_of_nonneg_right (b.property _ hb).1) hlt
      have hi₂ := lt_of_le_of_lt (le_add_of_nonneg_left (a.property _ ha).1) hlt
      rw [he i hi, coeff_cut, coeff_cut, ite_eq_left hi₂, ite_eq_left hi₁]
      rfl
    · intro i hi j hj hij
      exact Prod.ext hij (show ofDual i.2 = ofDual j.2 by rw [← he i hi, ← he j hj, hij])
  · intro i hi
    change coeff (cut p R a) i * coeff (cut p R b) (q - i) ≠ 0 at hi
    refine Finset.mem_image.mpr ⟨(toDual i, toDual (q - i)), (hs _).mpr ?_, rfl⟩
    rw [coeff_cut, coeff_cut] at hi
    exact ⟨fun h => hi (by simp only [h, ite_self, zero_mul]),
      fun h => hi (by simp only [h, ite_self, mul_zero]), add_sub_cancel ..⟩

/-- The nonzero terms of the coefficient function form a partially well ordered set
for the reverse order. -/
theorem support_pwo (x : C p R) : (Function.support (fun q : OrderDual ℚ =>
    coeff x (ofDual q))).IsPWO := by
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  apply a.val.isPWO_support.mono
  intro i hi
  change coeff (cut p R a) (ofDual i) ≠ 0 at hi
  rw [coeff_cut] at hi
  split at hi
  · exact hi
  · contradiction

/-- There are only finitely many decompositions relevant to any single coefficient. -/
theorem finite_pairs (x y : C p R) (q : ℚ) :
    {i : ℚ | coeff x i ≠ 0 ∧ coeff y (q - i) ≠ 0}.Finite := by
  let s := Finset.antidiagonal (support_pwo x) (support_pwo y) (toDual q)
  apply ((s.finite_toSet).image (fun i => ofDual i.1)).subset
  intro i hi
  refine ⟨(toDual i, toDual (q-i)), Finset.mem_antidiagonal.mpr ?_, rfl⟩
  exact ⟨hi.1, hi.2, show toDual (i + (q - i)) = toDual q by rw [add_sub_cancel]⟩

variable (p) {S : Type v} [CommRing S]

private def mapSeries (f : R →+* S) : series p R →+* series p S where
  toFun x := ⟨x.val.map f, by
    intro q h
    apply x.property q
    intro hx
    exact h (by rw [HahnSeries.map_coeff, hx, map_zero])⟩
  map_zero' := by
    apply Subtype.ext
    apply HahnSeries.ext
    funext i
    exact map_zero f
  map_one' := by
    apply Subtype.ext
    apply HahnSeries.ext
    funext i
    change f ((1 : H).coeff i) = (1 : HahnSeries (OrderDual ℚ) S).coeff i
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split <;> simp
  map_add' x y := by
    apply Subtype.ext
    apply HahnSeries.ext
    funext i
    exact map_add f (x.val.coeff i) (y.val.coeff i)
  map_mul' x y := Subtype.ext (HahnSeries.map_mul (x := x.val) (y := y.val) f.toNonUnitalRingHom)

/-- Apply a ring homomorphism coefficientwise. -/
def map (f : R →+* S) : C p R →+* C p S :=
  Ideal.Quotient.lift (tailIdeal p R) ((cut p S).comp (mapSeries p f)) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro q hq
    change f (x.val.coeff (toDual q)) = 0
    rw [hx q hq, map_zero])

@[simp] theorem coeff_map (f : R →+* S) (x : C p R) (q : ℚ) :
    coeff (map p f x) q = f (coeff x q) := by
  obtain ⟨a, rfl⟩ := cut_surjective p R x
  change coeff (cut p S (mapSeries p f a)) q = _
  rw [coeff_cut, coeff_cut]
  split
  · rfl
  · exact (map_zero f).symm

/-- Form a truncated series from any allowed reverse well ordered support. -/
def ofCoeff (f : ℚ → R) (hs : (Function.support (fun i : OrderDual ℚ => f (ofDual i))).IsPWO)
    (ha : ∀ q, f q ≠ 0 → Allowed p q) : C p R :=
  cut p R ⟨⟨fun i => f (ofDual i), hs⟩, ha⟩

theorem coeff_ofCoeff (f : ℚ → R) (hs ha) (q : ℚ) :
    coeff (ofCoeff p f hs ha) q = if q < p then f q else 0 :=
  coeff_cut _ _

end Langlands.DieudonneCovectors.CartierSeries
