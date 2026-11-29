import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.CharP.Basic

/-!
# The Artin–Schreier equation in power series

Let `p` be a prime and `R` a commutative ring in which `p` vanishes. For every power series
`g ∈ R⟦X⟧` with zero constant term, the Artin–Schreier equation `f ^ p - f = g` has exactly one
solution `f` with zero constant term. The `p`-th power of `f = Σ cₙ Xⁿ` is `Σ cₙ ^ p X^{pn}`
(Mathlib's `PowerSeries.map_frobenius_expand`), so the equation `f ^ p - f = g` amounts to the
coefficient recursion `cₙ = (if p ∣ n then c_{n/p} ^ p else 0) - gₙ`, which determines `cₙ` from
`g` and the coefficients of smaller index. No reducedness of `R` is used: Frobenius may kill
coefficients.
-/

noncomputable section

namespace Langlands.ArtinSchreier

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The coefficients `cₙ` of the solution of `f ^ p - f = g` with `c₀ = 0`, for a coefficient
sequence `g` with `g 0 = 0`: `c₀ = 0` and, for `n ≥ 1`,
`cₙ = (if 1 < p ∧ p ∣ n then c_{n/p} ^ p else 0) - gₙ`, a recursion on `n` since `n / p < n`
when `1 < p`. For a prime `p` the condition `1 < p ∧ p ∣ n` is `p ∣ n`
(`powerSeriesSolutionCoeff_succ`). -/
def powerSeriesSolutionCoeff (g : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    (if _h : 1 < p ∧ p ∣ n + 1 then powerSeriesSolutionCoeff g ((n + 1) / p) ^ p else 0) -
      g (n + 1)
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) _h.1

theorem powerSeriesSolutionCoeff_zero (g : ℕ → R) : powerSeriesSolutionCoeff p g 0 = 0 := by
  rw [powerSeriesSolutionCoeff]

variable [hp : Fact p.Prime]

theorem powerSeriesSolutionCoeff_succ (g : ℕ → R) (n : ℕ) :
    powerSeriesSolutionCoeff p g (n + 1) =
      (if p ∣ n + 1 then powerSeriesSolutionCoeff p g ((n + 1) / p) ^ p else 0) - g (n + 1) := by
  rw [powerSeriesSolutionCoeff]
  simp only [hp.out.one_lt, true_and, dite_eq_ite]

/-- In a ring of exponential characteristic `p`, the `n`-th coefficient of `f ^ p` is the
`p`-th power of the `(n / p)`-th coefficient of `f` if `p ∣ n`, and `0` otherwise. -/
theorem coeff_pow_char [ExpChar R p] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) =
      if p ∣ n then PowerSeries.coeff (n / p) f ^ p else 0 := by
  rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_expand]
  split_ifs
  · rfl
  · exact map_zero _

/-- **The Artin–Schreier equation in power series.** If `p` vanishes in `R` and `g ∈ R⟦X⟧` has
zero constant term, then `f ^ p - f = g` has a solution `f` with zero constant term. -/
theorem exists_pow_sub_eq (hR : (p : R) = 0) (g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0) :
    ∃ f : PowerSeries R, PowerSeries.constantCoeff f = 0 ∧ f ^ p - f = g := by
  rcases subsingleton_or_nontrivial R with hR' | hR'
  · refine ⟨0, Subsingleton.elim _ _, ?_⟩
    ext n
    exact Subsingleton.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 hR
  refine ⟨PowerSeries.mk (powerSeriesSolutionCoeff p fun n => PowerSeries.coeff n g), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      powerSeriesSolutionCoeff_zero]
  · ext n
    rw [map_sub, coeff_pow_char, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [dvd_zero, ↓reduceIte, Nat.zero_div, powerSeriesSolutionCoeff_zero,
        zero_pow hp.out.ne_zero, sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
    | succ n =>
      rw [powerSeriesSolutionCoeff_succ]
      ring

/-- **Uniqueness.** If `p` vanishes in `R`, `f ∈ R⟦X⟧` has zero constant term and
`f ^ p = f`, then `f = 0`. -/
theorem eq_zero_of_pow_eq_self (hR : (p : R) = 0) (f : PowerSeries R)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf : f ^ p = f) : f = 0 := by
  rcases subsingleton_or_nontrivial R with hR' | hR'
  · ext n
    exact Subsingleton.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 hR
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0]
    · rw [← hf, coeff_pow_char]
      split_ifs
      · rw [ih _ (Nat.div_lt_self hn hp.out.one_lt), zero_pow hp.out.ne_zero]
      · rfl

/-- **Existence and uniqueness.** If `p` vanishes in `R` and `g ∈ R⟦X⟧` has zero constant
term, then `f ^ p - f = g` has exactly one solution `f` with zero constant term. -/
theorem existsUnique_pow_sub_eq (hR : (p : R) = 0) (g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0) :
    ∃! f : PowerSeries R, PowerSeries.constantCoeff f = 0 ∧ f ^ p - f = g := by
  obtain ⟨f, hf0, hf⟩ := exists_pow_sub_eq p hR g hg
  refine ⟨f, ⟨hf0, hf⟩, ?_⟩
  rintro f' ⟨hf'0, hf'⟩
  have hadd : ∀ x y : PowerSeries R, (x + y) ^ p = x ^ p + y ^ p := by
    rcases subsingleton_or_nontrivial R with hR' | hR'
    · intro x y
      ext n
      exact Subsingleton.elim _ _
    have : CharP (PowerSeries R) p := (CharP.charP_iff_prime_eq_zero hp.out).2
      (by rw [← map_natCast (PowerSeries.C (R := R)) p, hR, map_zero])
    exact fun x y => add_pow_char x y p
  have hsub : (f' - f) ^ p = f' - f := by
    have h := hadd (f' - f) f
    rw [sub_add_cancel] at h
    have : f' ^ p - f' = f ^ p - f := hf'.trans hf.symm
    linear_combination this - h
  have := eq_zero_of_pow_eq_self p hR (f' - f) (by rw [map_sub, hf'0, hf0, sub_zero]) hsub
  exact sub_eq_zero.1 this

end Langlands.ArtinSchreier
