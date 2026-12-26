import Langlands.Endoscopy.Weighted.JacobianSeparator
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # A trace bound on a Jacobian in a Galois extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo MvPolynomial

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] {n : ℕ}

/-- Sum over conjugates of the point and the multiplier, keeping the coefficients
of the interpolating polynomial fixed. -/
def orbitTrace (G : Type*) [Group G] [MulSemiringAction G B] [Fintype G]
    (x : Fin n → B) (H : MvPolynomial (Fin n) B) (c : B) : B :=
  ∑ g : G, eval (g • x) H * (g • c)

variable [IsGaloisGroup G A B] (q : Ideal B)

private theorem orbitTrace_mem [Fintype G] (A : Type*) [CommRing A] [Algebra A B]
    [IsGaloisGroup G A B] (x : Fin n → B) (H : MvPolynomial (Fin n) B) (c : B)
    (hc : ∀ g : G, g • c ∈ q) : orbitTrace G x H c ∈ (q.under A).map (algebraMap A B) := by
  induction H using MvPolynomial.induction_on generalizing c with
  | C a =>
    have hfix (g : G) : g • (∑ h : G, h • c) = ∑ h : G, h • c := by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w c).symm)
    obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := A) _ hfix
    have hm : b ∈ q.under A := by
      rw [Ideal.mem_under, hb]
      exact q.sum_mem fun g _ => hc g
    simp only [orbitTrace, eval_C, ← Finset.mul_sum, ← hb]
    exact Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem _ hm)
  | add H K ih ik =>
    simp only [orbitTrace, map_add, add_mul, Finset.sum_add_distrib]
    exact Ideal.add_mem _ (ih c hc) (ik c hc)
  | mul_X H i ih =>
    have hi := ih (x i * c) (fun g => by
      rw [smul_mul']
      exact Ideal.mul_mem_left _ _ (hc g))
    simpa only [orbitTrace, smul_mul', map_mul, eval_X, Pi.smul_apply, mul_assoc] using hi

variable {k : Type*} [Field k] [Algebra k B] {f : Fin n → MvPolynomial (Fin n) k}
    {x : Fin n → B} {H : MvPolynomial (Fin n) B}

private theorem JacobianSeparator.trace_eq [Fintype G] (h : JacobianSeparator f x H)
    (hfree : ∀ g : G, g • x = x → g = 1)
    (hfix : ∀ (g : G) i, aeval (g • x) (f i) = aeval x (f i)) (c : B) :
    orbitTrace G x H c = c * aeval x (polynomialJacobian f) := by
  unfold orbitTrace
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [one_smul, one_smul, h.1, mul_comm]
  · intro g _ hg
    rw [h.2 _ (mt (hfree g) hg) (hfix g), zero_mul]

variable [IsDedekindDomain B] [Module.IsTorsionFree A B] [q.IsMaximal]

/-- If the conjugates of a point are distinct and lie in its polynomial fibre,
the Jacobian has order at least the ramification index minus one. -/
theorem jacobian_trace_bound [Finite G] [IsDomain A] (hp : q.under A ≠ ⊥)
    (hfree : ∀ g : G, g • x = x → g = 1)
    (hfix : ∀ (g : G) i, aeval (g • x) (f i) = aeval x (f i)) :
    q ^ q.ramificationIdx A ∣ q * Ideal.span {aeval x (polynomialJacobian f)} := by
  classical
  by_cases he : q.ramificationIdx A = 0
  · rw [he, pow_zero]; exact one_dvd _
  let := Fintype.ofFinite G
  obtain ⟨H, hH⟩ := jacobianSeparator_exists f x
  let p := q.under A
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hpB : p.map (algebraMap A B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  obtain ⟨I, _, hI⟩ := Ideal.eq_prime_pow_mul_coprime hpB q
  rw [← Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hpB inferInstance hq,
    Ideal.ramificationIdx'_eq_ramificationIdx p q hp] at hI
  have hn : I ≠ 0 := fun hi => hpB (by rw [hI, hi, mul_zero]; rfl)
  apply (mul_dvd_mul_iff_right hn).mp
  rw [← hI, mul_right_comm q, Ideal.dvd_iff_le]
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Ideal.mem_mul_span_singleton.mp hb
  rw [← hH.trace_eq hfree hfix c]
  apply orbitTrace_mem q A x H c
  intro g
  let e := q.ramificationIdx A
  have hpow : c ^ e ∈ p.map (algebraMap A B) := by
    rw [hI]
    have h := Ideal.pow_mem_pow hc e
    rw [mul_pow] at h
    exact (Ideal.mul_mono_right (Ideal.pow_le_self he)) h
  have hle : p.map (algebraMap A B) ≤ q.comap (MulSemiringAction.toRingHom G B g) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change g • algebraMap A B a ∈ q
    rw [smul_algebraMap]
    exact ha
  have hh : g • (c ^ e) ∈ q := hle hpow
  rw [smul_pow'] at hh
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance e hh

/-- A simple zero in the base divisible upstairs by the Jacobian squared
forces the ramification index to be at most two. -/
theorem jacobian_ramification_le_two [Finite G] [IsDedekindDomain A]
    (hfree : ∀ g : G, g • x = x → g = 1)
    (hfix : ∀ (g : G) i, aeval (g • x) (f i) = aeval x (f i))
    (a : A) (ha : a ∈ q.under A) (ha' : a ∉ (q.under A) ^ 2)
    (hd : aeval x (polynomialJacobian f) ^ 2 ∣ algebraMap A B a) :
    q.ramificationIdx A ≤ 2 := by
  let p := q.under A
  have ha0 : a ≠ 0 := fun e => ha' (e.symm ▸ Ideal.zero_mem _)
  have hp : p ≠ ⊥ := fun e => ha0 (Ideal.mem_bot.mp (e ▸ (show a ∈ p from ha)))
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hq' := Ideal.prime_of_isPrime hq inferInstance
  have hm : emultiplicity p (Ideal.span {a}) = ↑(1 : ℕ) := by
    apply emultiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha'
  have he := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha0)
    (Ideal.prime_of_isPrime hp inferInstance).irreducible hq'.irreducible hq
  rw [Ideal.map_span, Set.image_singleton, hm, Nat.cast_one, mul_one,
    Ideal.ramificationIdx'_eq_ramificationIdx p q hp] at he
  have ht := pow_dvd_pow_of_dvd (jacobian_trace_bound q hp hfree hfix) 2
  rw [← pow_mul, mul_pow, Ideal.span_singleton_pow] at ht
  have hh : q ^ (q.ramificationIdx A * 2) ∣ q ^ 2 * Ideal.span {algebraMap A B a} :=
    ht.trans (mul_dvd_mul dvd_rfl (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hd)))
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq',
    emultiplicity_pow_self_of_prime hq', he, ← Nat.cast_add, Nat.cast_le] at hh
  omega

end Langlands.Endoscopy.Weighted
