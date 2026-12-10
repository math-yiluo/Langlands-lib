import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.NumDen

/-!
# Removing root denominators
-/

namespace Langlands.Algebra.HarishChandra

open IsLocalization IsFractionRing

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- An element of the fraction field belongs to the domain if each prime
is avoided by some denominator of that element. -/
theorem isInteger_of_forall_prime (x : K)
    (h : ∀ p : A, Prime p → ∃ d : A, ¬p ∣ d ∧ IsInteger A (x * algebraMap A K d)) :
    IsInteger A x := by
  apply isInteger_of_isUnit_den
  by_contra hden
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hden
    (mem_nonZeroDivisors_iff_ne_zero.mp (den A x).2)
  have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  obtain ⟨d, hnd, b, hb⟩ := h p hp'
  have hnum := (num_mul_den_eq_num_iff_eq' (A := A) (x := x) (y := x)).mpr rfl
  have he : b * den A x = d * num A x := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, hb, mul_right_comm, ← hnum, mul_comm]
  have hpd' : p ∣ d * num A x := he ▸ dvd_mul_of_dvd_right hpd b
  rcases hp'.dvd_mul.mp hpd' with hd | hn
  · exact hnd hd
  · exact hp.not_isUnit ((num_den_reduced A x) hn hpd)

/-- If a common denominator is a product of prime factors, it suffices to
remove each class of associated factors in a separate localization. -/
theorem isInteger_of_omitting_associated_factors
    {ι : Type*} (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, Prime (f i))
    (x : K) (hAll : ∃ n : ℕ, IsInteger A (x * algebraMap A K ((∏ i ∈ s, f i) ^ n)))
    (hLocal : ∀ i ∈ s, ∃ t : Finset ι, t ⊆ s ∧ (∀ j ∈ t, ¬ Associated (f i) (f j)) ∧
      ∃ n : ℕ, IsInteger A (x * algebraMap A K ((∏ j ∈ t, f j) ^ n))) :
    IsInteger A x := by
  apply isInteger_of_forall_prime x
  intro p hp
  by_cases h : p ∣ ∏ i ∈ s, f i
  · obtain ⟨i, hi, hpi⟩ := (hp.dvd_finsetProd_iff _).mp h
    have hpa := hp.associated_of_dvd (hf i hi) hpi
    obtain ⟨t, hts, ht, n, hn⟩ := hLocal i hi
    refine ⟨_, fun hp' => ?_, hn⟩
    obtain ⟨j, hj, hpj⟩ := (hp.dvd_finsetProd_iff _).mp (hp.dvd_of_dvd_pow hp')
    exact ht j hj (hpa.symm.trans (hp.associated_of_dvd (hf j (hts hj)) hpj))
  · obtain ⟨n, hn⟩ := hAll
    exact ⟨_, fun h' => h (hp.dvd_of_dvd_pow h'), hn⟩

omit [IsDomain A] [UniqueFactorizationMonoid A] in
/-- An element from a localization away from `d` has a denominator
which is a power of `d`. -/
theorem exists_mul_pow_isInteger_of_away
    {S B : Type*} [CommRing S] [CommRing B] [Algebra A S] [Algebra A B]
    (d : A) [Away d S] (hd : IsUnit (algebraMap A B d)) (y : S) :
    ∃ n : ℕ, IsInteger A (Away.lift (S := S) d hd y * algebraMap A B (d ^ n)) := by
  obtain ⟨⟨b, q⟩, hq⟩ := IsLocalization.surj (Submonoid.powers d) y
  rcases q with ⟨q, n, hn⟩
  refine ⟨n, b, ?_⟩
  have he := congrArg (Away.lift (S := S) d hd) hq
  simpa only [map_mul, Away.lift_eq, hn] using he.symm

end Langlands.Algebra.HarishChandra
