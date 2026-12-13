import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Isolating one prime of a principal ideal by taking a power -/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Langlands.AbelianScheme.FrobeniusLieRank

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime]
  {w : HeightOneSpectrum (𝓞 L)}

omit [NumberField L] in
private theorem liesOver (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hp' := Nat.prime_iff_prime_int.mp hp.out
  refine ⟨((Ideal.isPrime_span_singleton_of_prime hp').isMaximal
    (Submodule.span_singleton_eq_bot.mp.mt hp'.ne_zero)).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ w.asIdeal
  simpa using hw

private theorem principal_power (I : Ideal (𝓞 L)) (hI : I ≠ 0) :
    (I ^ classNumber L).IsPrincipal := by
  have h := mem_nonZeroDivisors_of_ne_zero hI
  have he := pow_card_eq_one (x := ClassGroup.mk0 ⟨I, h⟩)
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at he
  exact he

omit hp in
/-- Factor a power into the given prime part and its complement. Powers of
`1-x` and `x` respectively are divisible by those two factors. -/
theorem split_prime_part (hw : (p : 𝓞 L) ∈ w.asIdeal)
    {π x : 𝓞 L} (hπ : π ≠ 0) (hdiv : ∃ t : ℕ, π ∣ (p : 𝓞 L) ^ t)
    (hx : (p : 𝓞 L) ∣ x ^ 2 - x)
    (hs : ∀ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal →
      (x - 1 ∈ v.asIdeal ↔ v = w)) :
    ∃ (h : ℕ) (a b : 𝓞 L), h ≠ 0 ∧ π ^ h = a * b ∧
      (∃ i : ℕ, a ∣ (1 - x) ^ i) ∧ (∃ j : ℕ, b ∣ x ^ j) ∧
      Ideal.span {a} = w.asIdeal ^ (h * multiplicity w.asIdeal (Ideal.span {π})) := by
  let h := classNumber L
  let m := multiplicity w.asIdeal (Ideal.span {π})
  have hf : FiniteMultiplicity w.asIdeal (Ideal.span {π}) :=
    FiniteMultiplicity.of_prime_left w.prime (Submodule.span_singleton_eq_bot.mp.mt hπ)
  have hmh : multiplicity w.asIdeal (Ideal.span {π ^ h}) = h * m := by
    rw [← Ideal.span_singleton_pow, hf.multiplicity_pow w.prime]
  obtain ⟨a, ha⟩ := (Submodule.isPrincipal_iff _).mp
    (principal_power (w.asIdeal ^ m) (pow_ne_zero _ w.prime.ne_zero))
  change (w.asIdeal ^ m) ^ h = Ideal.span {a} at ha
  rw [← pow_mul, mul_comm m] at ha
  have hd := pow_multiplicity_dvd w.asIdeal (Ideal.span {π ^ h})
  rw [hmh, ha, Ideal.dvd_span_singleton, Ideal.mem_span_singleton] at hd
  obtain ⟨b, hb⟩ := hd
  have hb' : b ∉ w.asIdeal := by
    intro hbw
    have he : w.asIdeal ^ (h * m + 1) ∣ Ideal.span {π ^ h} := by
      rw [pow_succ, ha, hb, ← Ideal.span_singleton_mul_span_singleton]
      exact mul_dvd_mul_left _ (Ideal.dvd_span_singleton.mpr hbw)
    have hf' : FiniteMultiplicity w.asIdeal (Ideal.span {π ^ h}) :=
      FiniteMultiplicity.of_prime_left w.prime
        (Submodule.span_singleton_eq_bot.mp.mt (pow_ne_zero _ hπ))
    exact (hf'.multiplicity_lt_iff_not_dvd.mp (hmh ▸ Nat.lt_succ_self _)) he
  refine ⟨h, a, b, classNumber_ne_zero L, hb, ⟨h * m, ?_⟩, ?_, ha.symm⟩
  · rw [← Ideal.mem_span_singleton, ← ha]
    exact Ideal.pow_mem_pow (by simpa using w.asIdeal.neg_mem ((hs w hw).mpr rfl)) _
  · suffices x ∈ (Ideal.span {b}).radical by
      simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using this
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hbJ, hJ⟩
    have hbJ' := (Ideal.span_singleton_le_iff_mem _).mp hbJ
    have hπJ : π ∈ J := hJ.mem_of_pow_mem h (hb ▸ J.mul_mem_left a hbJ')
    obtain ⟨t, c, hc⟩ := hdiv
    have hpJ : (p : 𝓞 L) ∈ J := hJ.mem_of_pow_mem t (hc ▸ J.mul_mem_right c hπJ)
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      exact hπ hπJ
    let v : HeightOneSpectrum (𝓞 L) := ⟨J, hJ, hJ0⟩
    have hv : v ≠ w := fun e => hb' (e ▸ (show b ∈ v.asIdeal from hbJ'))
    have hxx : x * (x - 1) ∈ J := by
      rw [mul_sub, mul_one, ← pow_two]
      exact J.mem_of_dvd hx hpJ
    exact (hJ.mem_or_mem hxx).resolve_right (mt (hs v hpJ).mp hv)

/-- Compare the norm of the isolated prime part with a power of the
residue field cardinality and cancel the auxiliary exponent. -/
theorem valuation_of_prime_part (hw : (p : 𝓞 L) ∈ w.asIdeal)
    {π a : 𝓞 L} (hπ : π ≠ 0) {h q r d : ℕ} (hh : h ≠ 0) (hq : q = p ^ r)
    (ha : Ideal.span {a} = w.asIdeal ^ (h * multiplicity w.asIdeal (Ideal.span {π})))
    (hd : Ideal.absNorm (Ideal.span {a}) = (q ^ h) ^ d) :
    w.valuation L (π : L) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
      w.valuation L (q : L) ^ d := by
  let := liesOver hw
  have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : w.asIdeal.ramificationIdx ℤ =
      multiplicity w.asIdeal (Ideal.span {(p : 𝓞 L)}) := by
    have hm : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 L)} := by simp [Ideal.map_span]
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)})
      w.asIdeal (by rw [hm]; exact Submodule.span_singleton_eq_bot.mp.mt hp0), hm]
  rw [ha, map_pow, ← Ideal.pow_inertiaDeg p, hq, ← pow_mul, ← pow_mul, ← pow_mul] at hd
  have hd' : w.asIdeal.inertiaDeg ℤ * multiplicity w.asIdeal (Ideal.span {π}) = r * d := by
    apply mul_left_cancel₀ hh
    convert Nat.pow_right_injective hp.out.two_le hd using 1 <;> ring
  rw [hq, Nat.cast_pow, map_pow,
    show (π : L) = algebraMap (𝓞 L) L π from rfl,
    show (p : L) = algebraMap (𝓞 L) L (p : 𝓞 L) by simp,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.intValuation_eq_exp_neg_multiplicity hπ, w.intValuation_eq_exp_neg_multiplicity hp0,
    ← he, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← hd']
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

end Langlands.AbelianScheme.FrobeniusLieRank
