import Langlands.Global.PrimeToFiniteAdeles
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Positive rational normalization of away ideles -/

noncomputable section

open NumberField
open scoped NumberField BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

variable {p : ℕ}

local notation "Af" => PrimeToFiniteAdeles p
local notation "O" => primeToIntegralFiniteAdeles p
local notation "primeOf" => Rat.HeightOneSpectrum.primesEquiv

private local instance placePrimeFact (v : FinitePlace ℚ) :
    Fact (primeOf v).val.Prime := ⟨(primeOf v).property⟩

private def padicCoordinate (v : PrimeToFinitePlace p) : Af →+* Padic (primeOf v.val).val where
  toFun x := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.val (x v)
  map_one' := map_one _
  map_zero' := map_zero _
  map_mul' := fun x y => map_mul _ (x v) (y v)
  map_add' := fun x y => map_add _ (x v) (y v)

private theorem padicCoordinate_diagonal (v : PrimeToFinitePlace p) (q : ℚ) :
    padicCoordinate v (algebraMap ℚ Af q) = (q : Padic (primeOf v.val).val) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.val).commutes q

private theorem coordinate_mem_iff (v : PrimeToFinitePlace p) (a : Af) :
    a v ∈ v.val.adicCompletionIntegers ℚ ↔ 0 ≤ (padicCoordinate v a).valuation := by
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.val
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v.val
  change a v ∈ v.val.adicCompletionIntegers ℚ ↔ 0 ≤ (e (a v)).valuation
  constructor
  · intro ha
    exact PadicInt.valuation_coe_nonneg (x := ⟨e (a v), hb.mapsTo ha⟩)
  · intro ha
    by_cases hz : e (a v) = 0
    · have hzero : a v = 0 := e.injective (hz.trans e.map_zero.symm)
      simp [hzero]
    have hn : ‖e (a v)‖ ≤ 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hz]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (primeOf v.val).property.one_lt.le)
        (neg_nonpos.mpr ha)
    obtain ⟨x, hx, he⟩ :=
      hb.surjOn (show e (a v) ∈ PadicInt.subring (primeOf v.val).val from hn)
    exact e.injective he ▸ hx

/-- The additive valuation of an away idele at a retained finite place. -/
def awayIdeleValuation (a : Afˣ) (v : PrimeToFinitePlace p) : ℤ :=
  (padicCoordinate v a.val).valuation

private theorem awayIdeleValuation_mul (a b : Afˣ) (v : PrimeToFinitePlace p) :
    awayIdeleValuation (a * b) v = awayIdeleValuation a v + awayIdeleValuation b v := by
  unfold awayIdeleValuation
  rw [Units.val_mul, map_mul, Padic.valuation_mul]
  · exact ((a.isUnit).map (padicCoordinate v)).ne_zero
  · exact ((b.isUnit).map (padicCoordinate v)).ne_zero

private theorem awayIdeleValuation_inv (a : Afˣ) (v : PrimeToFinitePlace p) :
    awayIdeleValuation a⁻¹ v = -awayIdeleValuation a v := by
  change (↑(Units.map (padicCoordinate v).toMonoidHom a⁻¹) : Padic (primeOf v.val).val).valuation = _
  rw [map_inv, Units.val_inv_eq_inv_val, Padic.valuation_inv]
  rfl

local notation "diag" => Units.map (RingHom.toMonoidHom (algebraMap ℚ Af))

private theorem awayIdeleValuation_diagonal (q : ℚˣ) (v : PrimeToFinitePlace p) :
    awayIdeleValuation (diag q) v = padicValRat (primeOf v.val).val q.val := by
  change (padicCoordinate v (algebraMap ℚ Af q.val)).valuation = _
  rw [padicCoordinate_diagonal, Padic.valuation_ratCast]

/-- An away idele belongs to the integral unit group exactly when all its
retained valuations vanish. -/
theorem awayIdeleValuation_eq_zero_iff (a : Afˣ) :
    (∀ v, awayIdeleValuation a v = 0) ↔
      ∃ u : Oˣ, Units.map (primeToIntegralInclusion p).toMonoidHom u = a := by
  constructor
  · intro ha
    let b : O := ⟨a.val, (mem_primeToIntegralFiniteAdeles p _).mpr fun v =>
      (coordinate_mem_iff v a.val).mpr (ge_of_eq (ha v))⟩
    let c : O := ⟨(a⁻¹).val, (mem_primeToIntegralFiniteAdeles p _).mpr fun v =>
      (coordinate_mem_iff v (a⁻¹).val).mpr
        (show 0 ≤ awayIdeleValuation a⁻¹ v by rw [awayIdeleValuation_inv, ha]; simp)⟩
    refine ⟨Units.mkOfMulEqOne b c (Subtype.ext a.val_inv), Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ v
    let a := Units.map (primeToIntegralInclusion p).toMonoidHom u
    have ha : 0 ≤ awayIdeleValuation a v :=
      (coordinate_mem_iff v a.val).mp ((mem_primeToIntegralFiniteAdeles p _).mp u.val.property v)
    have hia : 0 ≤ awayIdeleValuation a⁻¹ v :=
      (coordinate_mem_iff v (a⁻¹).val).mp
        ((mem_primeToIntegralFiniteAdeles p _).mp (u⁻¹).val.property v)
    rw [awayIdeleValuation_inv] at hia
    exact le_antisymm (nonpos_of_neg_nonneg hia) ha

private theorem eventually_valuation_zero (a : Afˣ) :
    ∀ᶠ v in Filter.cofinite, awayIdeleValuation a v = 0 := by
  filter_upwards [a.val.2, (a⁻¹).val.2] with v hv hiv
  have ha := (coordinate_mem_iff v a.val).mp hv
  have hia : 0 ≤ awayIdeleValuation a⁻¹ v := (coordinate_mem_iff v (a⁻¹).val).mp hiv
  rw [awayIdeleValuation_inv] at hia
  exact le_antisymm (nonpos_of_neg_nonneg hia) ha

private theorem place_mem_iff_prime_ne (v : FinitePlace ℚ) [Fact p.Prime] :
    (p : 𝓞 ℚ) ∉ v.asIdeal ↔ (primeOf v).val ≠ p := by
  have he : (primeOf v).val ∣ p ↔ (p : 𝓞 ℚ) ∈ v.asIdeal := by
    change Rat.HeightOneSpectrum.natGenerator v ∣ p ↔ _
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
    simpa only [map_natCast] using
      (show Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (p : 𝓞 ℚ) ∈
        v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) ↔ (p : 𝓞 ℚ) ∈ v.asIdeal from
          Ideal.apply_mem_of_equiv_iff)
  exact (not_congr he.symm).trans
    (not_congr (Nat.prime_dvd_prime_iff_eq (primeOf v).property (Fact.out : p.Prime)))

private theorem padicValRat_prime_of_ne {q l : ℕ} [Fact q.Prime] (hl : l.Prime) (hne : q ≠ l) :
    padicValRat q (l : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  have hn : ¬ q ∣ l := fun hd => hne
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) hl).mp hd)
  exact_mod_cast padicValNat.eq_zero_of_not_dvd hn

private theorem padicValRat_prod {J : Type*} (q : ℕ) [Fact q.Prime]
    (s : Finset J) (f : J → ℚ) (hf : ∀ j ∈ s, f j ≠ 0) :
    padicValRat q (∏ j ∈ s, f j) = ∑ j ∈ s, padicValRat q (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ k ∈ s, f k ≠ 0 := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      padicValRat.mul (hf j (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hs),
      ih hs]

private theorem eq_one_of_valuations_zero (r : ℚ) (hr : 0 < r)
    (h : ∀ q : Nat.Primes, padicValRat q.val r = 0) : r = 1 := by
  have hz (q : Nat.Primes) : padicValNat q.val r.num.natAbs = 0 ∧ padicValNat q.val r.den = 0 := by
    have he := h q
    change (padicValNat q.val r.num.natAbs : ℤ) - padicValNat q.val r.den = 0 at he
    rcases r.num_or_den_zero_padicVal q.property with hnum | hden
    · change padicValNat q.val r.num.natAbs = 0 at hnum
      omega
    · omega
  have nat_eq_one (n : ℕ) (hn : n ≠ 0) (hnval : ∀ q : Nat.Primes, padicValNat q.val n = 0) :
      n = 1 := by
    by_contra hn1
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn1
    let : Fact q.Prime := ⟨hq⟩
    exact (dvd_iff_padicValNat_ne_zero hn).mp hd (hnval ⟨q, hq⟩)
  have hnumpos := Rat.num_pos.mpr hr
  have hnum : r.num.natAbs = 1 := nat_eq_one _ (by omega) (fun q => (hz q).1)
  have hden : r.den = 1 := nat_eq_one _ r.den_ne_zero (fun q => (hz q).2)
  rw [← Rat.coe_int_num_of_den_eq_one hden, show r.num = 1 by omega, Int.cast_one]

/-- A unit of the away finite adeles admits a unique positive rational
rescaling with zero valuation at the excluded prime and integral unit image. -/
theorem existsUnique_positive_awayIdele_normalization [Fact p.Prime] (a : Afˣ) :
    ∃! r : ℚˣ, 0 < r.val ∧ padicValRat p r.val = 0 ∧
      ∀ v, awayIdeleValuation (diag r * a) v = 0 := by
  classical
  let s := (Filter.eventually_cofinite.mp (eventually_valuation_zero a)).toFinset
  let f (v : PrimeToFinitePlace p) : ℚ := ((primeOf v.val).val : ℚ) ^ (-awayIdeleValuation a v)
  have hf (v : PrimeToFinitePlace p) : 0 < f v :=
    zpow_pos (Nat.cast_pos.mpr (primeOf v.val).property.pos) _
  let r : ℚˣ := Units.mk0 (∏ v ∈ s, f v) (Finset.prod_pos (fun v _ => hf v)).ne'
  have hrp : padicValRat p r.val = 0 := by
    change padicValRat p (∏ v ∈ s, f v) = 0
    rw [padicValRat_prod p s f (fun v _ => (hf v).ne')]
    apply Finset.sum_eq_zero
    intro v hv
    rw [show f v = _ from rfl, padicValRat.zpow,
      padicValRat_prime_of_ne (primeOf v.val).property, mul_zero]
    exact ((place_mem_iff_prime_ne v.val).mp v.property).symm
  have hrv (v : PrimeToFinitePlace p) : awayIdeleValuation (diag r * a) v = 0 := by
    rw [awayIdeleValuation_mul, awayIdeleValuation_diagonal]
    change padicValRat (primeOf v.val).val (∏ w ∈ s, f w) + awayIdeleValuation a v = 0
    rw [padicValRat_prod (primeOf v.val).val s f (fun w _ => (hf w).ne'),
      Finset.sum_eq_single v]
    · rw [show f v = _ from rfl, padicValRat.zpow,
        padicValRat.self (primeOf v.val).property.one_lt, mul_one, neg_add_cancel]
    · intro w hw hne
      have hprime : (primeOf v.val).val ≠ (primeOf w.val).val := fun he =>
        hne (Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext he.symm)))
      rw [show f w = _ from rfl, padicValRat.zpow,
        padicValRat_prime_of_ne (primeOf w.val).property hprime, mul_zero]
    · intro hv
      have hz : awayIdeleValuation a v = 0 := by simpa [s] using hv
      simp [f, hz, padicValRat.one]
  refine ⟨r, ⟨Finset.prod_pos (fun v _ => hf v), hrp, hrv⟩, ?_⟩
  intro t ⟨htpos, htp, htv⟩
  apply Units.ext
  apply (div_eq_one_iff_eq r.ne_zero).mp
  apply eq_one_of_valuations_zero _ (div_pos htpos (Finset.prod_pos (fun v _ => hf v)))
  intro q
  let : Fact q.val.Prime := ⟨q.property⟩
  change padicValRat q.val (t.val / r.val) = 0
  rw [padicValRat.div (p := q.val) t.ne_zero r.ne_zero]
  by_cases hq : q.val = p
  · simp [hq, htp, hrp]
  · let v : PrimeToFinitePlace p := ⟨Rat.HeightOneSpectrum.primesEquiv.symm q,
      (place_mem_iff_prime_ne _).mpr (by simpa using hq)⟩
    have h₁ := htv v
    have h₂ := hrv v
    rw [awayIdeleValuation_mul, awayIdeleValuation_diagonal] at h₁ h₂
    have hv : (primeOf v.val).val = q.val :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q)
    rw [hv] at h₁ h₂
    omega

#print axioms padicCoordinate_diagonal
#print axioms coordinate_mem_iff
#print axioms awayIdeleValuation_mul
#print axioms awayIdeleValuation_inv
#print axioms awayIdeleValuation_diagonal
#print axioms awayIdeleValuation_eq_zero_iff
#print axioms eventually_valuation_zero
#print axioms place_mem_iff_prime_ne
#print axioms padicValRat_prime_of_ne
#print axioms padicValRat_prod
#print axioms eq_one_of_valuations_zero
#print axioms existsUnique_positive_awayIdele_normalization

end Langlands.Global
