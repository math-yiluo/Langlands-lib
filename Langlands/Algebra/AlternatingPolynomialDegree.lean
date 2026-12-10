import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Divisibility and degree of polynomials alternating across hyperplanes -/

open Function MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {K σ ι : Type*} [Field K] [CharZero K]

local notation "R" => MvPolynomial σ K

/-- A polynomial is alternating under a family of substitutions if each
substitution sends it to its negative. -/
def IsAlternatingUnderSubstitution (r : ι → R →ₐ[K] R) (p : R) : Prop :=
  ∀ i, r i p = -p

private theorem dvd_of_substitution_neg (l : R) (r : R →ₐ[K] R)
    (hfix : ∀ j, l ∣ r (X j) - X j) {p : R} (hp : r p = -p) : l ∣ p := by
  let I := Ideal.span {l}
  let q := Ideal.Quotient.mkₐ K I
  have hr : q.comp r = q := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (r (X j)) = q (X j)
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      show I = Ideal.span {l} from rfl, Ideal.mem_span_singleton]
    exact hfix j
  have hpq := DFunLike.congr_fun hr p
  change q (r p) = q p at hpq
  rw [hp, map_neg] at hpq
  have h2 : (2 : K) • q p = 0 := by
    rw [two_smul]
    exact (congrArg (fun z ↦ z + q p) hpq.symm).trans (neg_add_cancel _)
  have hq : q p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    show I = Ideal.span {l} from rfl, Ideal.mem_span_singleton] at hq
  exact hq

variable [Fintype ι]

omit [CharZero K] in
private theorem irreducible_of_totalDegree_one {p : R} (hp : p.totalDegree = 1) :
    Irreducible p := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one hp
  intro a ha
  have hp₀ : p ≠ 0 := by
    intro he
    rw [he, totalDegree_zero] at hp
    omega
  obtain ⟨m, hm⟩ : ∃ m, p.coeff m ≠ 0 := by
    by_contra! h
    apply hp₀
    ext m
    simp [h]
  exact isUnit_iff_ne_zero.mpr fun he ↦ hm (by simpa [he] using ha m)

/-- A polynomial alternating under substitutions that fix the corresponding
hyperplanes is divisible by the product of their pairwise nonassociated linear equations. -/
theorem prod_dvd_of_isAlternatingUnderSubstitution (l : ι → R) (r : ι → R →ₐ[K] R)
    (hdeg : ∀ i, (l i).totalDegree = 1)
    (hDistinct : Pairwise fun i j ↦ ¬ Associated (l i) (l j))
    (hfix : ∀ i j, l i ∣ r i (X j) - X j)
    {p : R} (hp : IsAlternatingUnderSubstitution r p) :
    (∏ i, l i) ∣ p := by
  have hirr (i : ι) := irreducible_of_totalDegree_one (hdeg i)
  refine Fintype.prod_dvd_of_isRelPrime (s := l) (fun i j hij ↦ ?_) fun i ↦ ?_
  · exact (hirr i).isRelPrime_iff_not_dvd.mpr fun hd ↦
      hDistinct hij ((hirr i).associated_of_dvd (hirr j) hd)
  · exact dvd_of_substitution_neg (l i) (r i) (hfix i) (hp i)

/-- An alternating polynomial of degree lower than the number of the
distinct reflecting hyperplanes vanishes. -/
theorem eq_zero_of_totalDegree_lt_of_isAlternatingUnderSubstitution
    (l : ι → R) (r : ι → R →ₐ[K] R)
    (hdeg : ∀ i, (l i).totalDegree = 1)
    (hDistinct : Pairwise fun i j ↦ ¬ Associated (l i) (l j))
    (hfix : ∀ i j, l i ∣ r i (X j) - X j)
    {p : R} (hp : IsAlternatingUnderSubstitution r p) (hpd : p.totalDegree < Fintype.card ι) :
    p = 0 := by
  classical
  have hne (i : ι) : l i ≠ 0 := (irreducible_of_totalDegree_one (hdeg i)).ne_zero
  have hprod (S : Finset ι) : (∏ i ∈ S, l i).totalDegree = S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        totalDegree_mul_of_isDomain (hne i) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j),
        hdeg, ih, Nat.add_comm]
  by_contra h0
  have hle := totalDegree_le_of_dvd_of_isDomain
    (prod_dvd_of_isAlternatingUnderSubstitution l r hdeg hDistinct hfix hp) h0
  rw [hprod Finset.univ, Finset.card_univ] at hle
  exact (not_lt_of_ge hle) hpd

end Langlands.Algebra
