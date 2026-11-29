import Langlands.Correspondence.Laumon.ArtinSchreierComparison
import Langlands.RingTheory.PowerSeriesArtinSchreier

/-!
# Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`: proof

This module proves `ArtinSchreierLaurentPolynomialStatement` (Katz 1986, (1.4.5), p. 80): for a
prime `p` and a ring `R` in which `p` vanishes, `artinSchreierLaurentHom R : R[T] → R((u))`,
`u = T⁻¹`, induces a bijection of Artin–Schreier quotients.

Every Laurent series is the image of a polynomial plus a power series in `u` with zero constant
term (`exists_eq_artinSchreierLaurentHom_add_ofPowerSeries`). The Artin–Schreier map is additive
and commutes with both ring maps, and every power series with zero constant term is the image of
one (`Langlands.ArtinSchreier.exists_pow_sub_eq`). This gives surjectivity. For injectivity, an
image of a polynomial has no positive power of `u` and a power series with zero constant term has
no nonpositive power, so the two parts of a relation separate.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

open Polynomial

variable {R : Type*} [CommRing R]

/-- The image of `monomial k r` under `artinSchreierLaurentHom` is `r u ^ (-k)`, i.e. `r Tᵏ`. -/
theorem artinSchreierLaurentHom_monomial (k : ℕ) (r : R) :
    artinSchreierLaurentHom R (monomial k r) = HahnSeries.single (-(k : ℤ)) r := by
  rw [artinSchreierLaurentHom, coe_eval₂RingHom, eval₂_monomial, HahnSeries.single_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, one_pow, mul_one, zero_add]
  congr 1
  simp

/-- The coefficients of the image of a polynomial: the coefficient of `u ^ n` is the coefficient
of `T ^ (-n)` for `n ≤ 0`, and `0` for `n > 0`. -/
theorem artinSchreierLaurentHom_coeff (a : R[X]) (n : ℤ) :
    (artinSchreierLaurentHom R a).coeff n = if n ≤ 0 then a.coeff (-n).toNat else 0 := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, HahnSeries.coeff_add, ha, hb]
    split_ifs <;> simp
  | monomial k r =>
    rw [artinSchreierLaurentHom_monomial, HahnSeries.coeff_single, coeff_monomial]
    by_cases hn : n ≤ 0
    · rw [ite_eq_left hn]
      by_cases hk : n = -(k : ℤ)
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]
    · rw [ite_eq_right hn, ite_eq_right (by omega)]

/-- **Splitting a Laurent series.** Every `x ∈ R((u))` is the image of a polynomial in `T = u⁻¹`
plus a power series in `u` with zero constant term. -/
theorem exists_eq_artinSchreierLaurentHom_add_ofPowerSeries (x : LaurentSeries R) :
    ∃ (a : R[X]) (g : PowerSeries R), PowerSeries.constantCoeff g = 0 ∧
      x = artinSchreierLaurentHom R a + HahnSeries.ofPowerSeries ℤ R g := by
  refine ⟨∑ k ∈ Finset.range ((-x.order).toNat + 1), monomial k (x.coeff (-(k : ℤ))),
    PowerSeries.mk fun n => if n = 0 then 0 else x.coeff n, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]
  · ext n
    rw [HahnSeries.coeff_add, artinSchreierLaurentHom_coeff, PowerSeries.coeff_coe,
      finsetSum_coeff]
    simp only [coeff_monomial, PowerSeries.coeff_mk]
    rw [Finset.sum_ite_eq']
    by_cases hn : n ≤ 0
    · rw [ite_eq_left hn]
      by_cases hN : (-n).toNat ∈ Finset.range ((-x.order).toNat + 1)
      · rw [ite_eq_left hN]
        have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
        rw [this]
        by_cases hn0 : n < 0
        · rw [ite_eq_left hn0, add_zero]
        · rw [ite_eq_right hn0, ite_eq_left (by omega), add_zero]
      · rw [ite_eq_right hN, zero_add]
        rw [Finset.mem_range] at hN
        have hlt : n < x.order := by omega
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt]
        by_cases hn0 : n < 0
        · rw [ite_eq_left hn0]
        · rw [ite_eq_right hn0, ite_eq_left (by omega)]
    · rw [ite_eq_right hn, zero_add, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      omega

variable (p : ℕ) [Fact p.Prime]

/-- The induced map of Artin–Schreier quotients sends the class of `b` to the class of `φ b`. -/
theorem artinSchreierQuotientMap_mk {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C)
    (hB : (p : B) = 0) (b : B) :
    artinSchreierQuotientMap p φ hB (QuotientAddGroup.mk b) = QuotientAddGroup.mk (φ b) :=
  rfl

/-- The Artin–Schreier map commutes with ring maps. -/
theorem map_artinSchreierAddHom {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C)
    (hB : (p : B) = 0) (hC : (p : C) = 0) (b : B) :
    φ (artinSchreierAddHom p hB b) = artinSchreierAddHom p hC (φ b) := by
  rw [artinSchreierAddHom_apply, artinSchreierAddHom_apply, map_sub, map_pow]

/-- **Artin–Schreier quotients of `R[T]` and `R((T⁻¹))`** (Katz 1986, (1.4.5), p. 80).
`ArtinSchreierLaurentPolynomialStatement` holds. -/
theorem artinSchreierLaurentPolynomial : ArtinSchreierLaurentPolynomialStatement.{u} := by
  intro p _ R _ hR
  have hA : (p : R[X]) = 0 := natCast_eq_zero_of_ringHom p Polynomial.C hR
  have hL : (p : LaurentSeries R) = 0 :=
    natCast_eq_zero_of_ringHom p (artinSchreierLaurentHom R) hA
  have hP : (p : PowerSeries R) = 0 := natCast_eq_zero_of_ringHom p PowerSeries.C hR
  constructor
  · intro q₁ q₂ h
    induction q₁ using QuotientAddGroup.induction_on with | H a₁ => ?_
    induction q₂ using QuotientAddGroup.induction_on with | H a₂ => ?_
    rw [artinSchreierQuotientMap_mk, artinSchreierQuotientMap_mk, QuotientAddGroup.eq] at h
    rw [QuotientAddGroup.eq]
    obtain ⟨z, hz⟩ := h
    obtain ⟨c, g, hg, rfl⟩ := exists_eq_artinSchreierLaurentHom_add_ofPowerSeries z
    refine ⟨c, ?_⟩
    set d := -a₁ + a₂ - artinSchreierAddHom p hA c with hd
    have key : artinSchreierLaurentHom R d =
        HahnSeries.ofPowerSeries ℤ R (artinSchreierAddHom p hP g) := by
      calc artinSchreierLaurentHom R d
          = artinSchreierLaurentHom R (-a₁ + a₂) -
              artinSchreierLaurentHom R (artinSchreierAddHom p hA c) := by rw [hd, map_sub]
        _ = artinSchreierAddHom p hL (artinSchreierLaurentHom R c +
                HahnSeries.ofPowerSeries ℤ R g) -
              artinSchreierAddHom p hL (artinSchreierLaurentHom R c) := by
            rw [map_add, map_neg, ← hz, map_artinSchreierAddHom p _ hA hL]
        _ = artinSchreierAddHom p hL (HahnSeries.ofPowerSeries ℤ R g) := by
            rw [map_add]
            abel
        _ = HahnSeries.ofPowerSeries ℤ R (artinSchreierAddHom p hP g) :=
            (map_artinSchreierAddHom p _ hP hL g).symm
    have hd0 : d = 0 := by
      ext k
      have hk := congrArg (fun y => HahnSeries.coeff y (-(k : ℤ))) key
      simp only [artinSchreierLaurentHom_coeff, PowerSeries.coeff_coe] at hk
      rw [ite_eq_left (by omega), show (-(-(k : ℤ))).toNat = k by omega] at hk
      rw [hk, coeff_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [ite_eq_right (by omega), Nat.cast_zero, neg_zero, Int.natAbs_zero,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          artinSchreierAddHom_apply, map_sub, map_pow, hg, zero_pow (Fact.out : p.Prime).ne_zero,
          sub_zero]
      · rw [ite_eq_left (by omega)]
    rw [hd, sub_eq_zero] at hd0
    exact hd0.symm
  · intro q
    induction q using QuotientAddGroup.induction_on with | H z => ?_
    obtain ⟨c, g, hg, rfl⟩ := exists_eq_artinSchreierLaurentHom_add_ofPowerSeries z
    obtain ⟨f, -, hf⟩ := Langlands.ArtinSchreier.exists_pow_sub_eq p hR g hg
    refine ⟨QuotientAddGroup.mk c, ?_⟩
    rw [artinSchreierQuotientMap_mk, QuotientAddGroup.eq]
    refine ⟨HahnSeries.ofPowerSeries ℤ R f, ?_⟩
    rw [← map_artinSchreierAddHom p _ hP hL, artinSchreierAddHom_apply, hf]
    abel

end Langlands.Henniart.Laumon
