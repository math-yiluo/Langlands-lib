import Langlands.Shimura.PEL.HarrisKottwitzVirtualPadicNorm
import Mathlib.RingTheory.WittVector.Isocrystal

/-! # The normalized valuation of Witt fractions -/

noncomputable section
open IsDedekindDomain IsLocalRing
open scoped WithZero NumberField

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzUnramified

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "ι" => algebraMap W F

private def wittPrime : HeightOneSpectrum W where
  asIdeal := maximalIdeal W
  isPrime := inferInstance
  ne_bot := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p),
      Ne, Ideal.span_singleton_eq_bot]
    exact WittVector.p_nonzero p k

/-- The valuation on the Witt fraction field with $v(p)=\exp(-1)$. -/
def wittValuation : Valuation F ℤᵐ⁰ := (wittPrime p k).valuation F

local notation "ν" => wittValuation p k

theorem wittValuation_p : ν p = WithZero.exp (-1 : ℤ) := by
  rw [← map_natCast ι, wittValuation, HeightOneSpectrum.valuation_of_algebraMap]
  exact (wittPrime p k).intValuation_singleton (WittVector.p_nonzero p k)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p))

theorem wittValuation_unit (u : Wˣ) : ν (ι u.val) = 1 := by
  rw [wittValuation, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact notMem_maximalIdeal.mpr u.isUnit

theorem wittValuation_frobenius (x : F) : ν (WittVector.FractionRing.frobenius p k x) = ν x := by
  have h (a : W) : ν (WittVector.FractionRing.frobenius p k (ι a)) = ν (ι a) := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
      (WittVector.irreducible p)
    rw [WittVector.FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp only [map_mul, map_pow, map_natCast, wittValuation_unit,
      show ν (ι (WittVector.frobeniusEquiv p k u.val)) = 1 from
        wittValuation_unit p k (Units.map (WittVector.frobeniusEquiv p k).toMonoidHom u)]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective W x
  rw [map_div₀, map_div₀, map_div₀, h, h]

private theorem val_unit_nat {R : Type} [Field R] (v : Valuation R ℤᵐ⁰)
    (hp : v (p : R) = WithZero.exp (-1 : ℤ)) (n : ℕ) (hn : ¬p ∣ n) : v (n : R) = 1 := by
  have hle (m : ℕ) : v (m : R) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (map_one v).le)
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn).symm (Fact.out : p.Prime).one_lt
  have he : (n : R) * m = 1 + p * (↑(n * m / p) : R) := by
    have H : n * m = 1 + p * (n * m / p) := by
      simpa only [hm] using (Nat.mod_add_div (n*m) p).symm
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R) H
  have hlt : v ((p : R) * ↑(n * m / p)) < v 1 := by
    rw [map_mul, hp, map_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) (by simp)
  have he' : v (n : R) * v (m : R) = 1 := by
    rw [← map_mul, he, v.map_add_eq_of_lt_left hlt, map_one]
  exact le_antisymm (hle _) (he'.symm.le.trans (mul_le_of_le_one_right' (hle _)))

private theorem val_rat {R S : Type} [Field R] [Field S] [Algebra ℚ R] [Algebra ℚ S]
    (v : Valuation R ℤᵐ⁰) (w : Valuation S ℤᵐ⁰) (hv : v (p : R) = WithZero.exp (-1 : ℤ))
    (hw : w (p : S) = WithZero.exp (-1 : ℤ)) (x : ℚ) :
    v (algebraMap ℚ R x) = w (algebraMap ℚ S x) := by
  have h (n : ℕ) : v (n : R) = w (n : S) := by
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨m, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
    simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hv, hw, val_unit_nat p v hv a ha,
      val_unit_nat p w hw a ha]
  have hi (n : ℤ) : v (n : R) = w (n : S) := by
    cases n with
    | ofNat n => simpa using h n
    | negSucc n => rw [Int.cast_negSucc, Int.cast_negSucc, Valuation.map_neg, Valuation.map_neg]; exact h _
  conv_lhs => rw [← Rat.num_div_den x, map_div₀, map_intCast, map_natCast, map_div₀, hi, h]
  conv_rhs => rw [← Rat.num_div_den x, map_div₀, map_intCast, map_natCast, map_div₀]

attribute [local instance 2500] HeightOneSpectrum.instAlgebraAdicCompletion

private theorem rationalPrimePlace_valuation_prime (p : ℕ) [Fact p.Prime] :
    (Valued.v (p : BaseField p) : ℤᵐ⁰) = WithZero.exp (-1 : ℤ) := by
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hspan : (rationalPrimePlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    change (Ideal.span {(p : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  simpa only [map_natCast] using
    (show (Valued.v (algebraMap ℚ (BaseField p) (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ))) : ℤᵐ⁰) =
        WithZero.exp (-1 : ℤ) from by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (rationalPrimePlace p).intValuation_singleton hp0 hspan)


theorem wittValuation_rational [Algebra ℚ F] (x : ℚˣ) :
    ν (algebraMap ℚ F x.val) = WithZero.exp (-rationalOrder p x) := by
  rw [val_rat p ν Valued.v (wittValuation_p p k) (rationalPrimePlace_valuation_prime p),
    rationalOrder, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr x.ne_zero)

/-- Additive order for determinant calculations. As for `WithZero.log`, the
value at zero is set to zero. -/
def wittOrder (x : F) : ℤ := -WithZero.log (ν x)

theorem wittOrder_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    wittOrder p k (x*y) = wittOrder p k x + wittOrder p k y := by
  simp only [wittOrder, map_mul, WithZero.log_mul ((ν).ne_zero_iff.mpr hx)
    ((ν).ne_zero_iff.mpr hy), neg_add]

theorem wittOrder_pow (x : F) (n : ℕ) :
    wittOrder p k (x^n) = n * wittOrder p k x := by
  simp only [wittOrder, map_pow, WithZero.log_pow, nsmul_eq_mul, mul_neg]

theorem wittOrder_frobenius (x : F) :
    wittOrder p k (WittVector.FractionRing.frobenius p k x) = wittOrder p k x := by
  rw [wittOrder, wittValuation_frobenius]; rfl

theorem wittOrder_rational [Algebra ℚ F] (x : ℚˣ) :
    wittOrder p k (algebraMap ℚ F x.val) = rationalOrder p x := by
  rw [wittOrder, wittValuation_rational, WithZero.log_exp, neg_neg]

theorem wittOrder_p_zpow (n : ℤ) : wittOrder p k ((p : F) ^ n) = n := by
  simp [wittOrder, map_zpow₀, wittValuation_p]

end Langlands.Shimura.PEL.KottwitzPointCount
