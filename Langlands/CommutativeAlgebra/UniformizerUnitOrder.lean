import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Prime.Lemmas
import Langlands.CommutativeAlgebra.FibreLocalDomain
import Langlands.AnthropicFLT.Theorems.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime

/-! # Orders of units of `A[1/π]` at primes containing a prime element `π` -/

noncomputable section

universe u

open IsLocalRing

namespace Langlands.CommutativeAlgebra.UniformizerUnitOrder

section Order

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- The image of `π` in `L = A[1/π]`, as a unit. -/
def awayUnit (L : Type*) [CommRing L] [Algebra A L] (π : A) [IsLocalization.Away π L] : Lˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := L) π).unit

@[simp]
lemma coe_awayUnit (π : A) [IsLocalization.Away π L] :
    (awayUnit L π : L) = algebraMap A L π := rfl

lemma powers_le_nonZeroDivisors {π : A} (hπ : π ∈ nonZeroDivisors A) :
    Submonoid.powers π ≤ nonZeroDivisors A :=
  (Submonoid.powers_le).mpr hπ

/-- **Existence of the order.** Let `π` be a non-zero-divisor of `A`, `L = A[1/π]`, and `P` a
prime of `A` such that the localization `A_P` is a domain in which `π` is prime. Every unit
`c` of `L` is, up to a factor `s / t` with `s, t ∉ P`, an integral power of `π`. -/
theorem exists_zpow_mul (π : A) [IsLocalization.Away π L] (hπ : π ∈ nonZeroDivisors A)
    {Ap : Type*} [CommRing Ap] [Algebra A Ap] (P : Ideal A) [P.IsPrime]
    [IsLocalization.AtPrime Ap P] [IsDomain Ap] (hprime : Prime (algebraMap A Ap π)) (c : Lˣ) :
    ∃ (n : ℤ) (s t : A), s ∉ P ∧ t ∉ P ∧
      algebraMap A L t * c = algebraMap A L s * ((awayUnit L π ^ n : Lˣ) : L) := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := L) π (c : L)
  obtain ⟨l, a', ha'⟩ := IsLocalization.Away.surj (S := L) π ((c⁻¹ : Lˣ) : L)
  -- `a * a' = π ^ (k + l)` in `A`
  have hL : algebraMap A L (a * a') = algebraMap A L (π ^ (k + l)) := by
    rw [map_mul, ← ha, ← ha', map_pow, pow_add]
    calc (c : L) * algebraMap A L π ^ k * (((c⁻¹ : Lˣ) : L) * algebraMap A L π ^ l)
        = ((c : L) * ((c⁻¹ : Lˣ) : L)) * (algebraMap A L π ^ k * algebraMap A L π ^ l) := by
          ring
      _ = algebraMap A L π ^ k * algebraMap A L π ^ l := by
          rw [Units.mul_inv, one_mul]
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers π) L).mp hL
  have hmnz : m ∈ nonZeroDivisors A := powers_le_nonZeroDivisors hπ hm
  have hA : a * a' = π ^ (k + l) := by
    have := hm'
    simp only at this
    exact (mul_cancel_left_mem_nonZeroDivisors hmnz).mp this
  -- in `A_P`, `a` is associated to a power of `π`
  have hdvd : algebraMap A Ap a ∣ algebraMap A Ap π ^ (k + l) :=
    ⟨algebraMap A Ap a', by rw [← map_mul, hA, map_pow]⟩
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow hprime (k + l)).mp hdvd
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective P.primeCompl ((u⁻¹ : Apˣ) : Ap)
  simp only at hst
  have hs : s ∈ P.primeCompl := by
    rw [← IsLocalization.AtPrime.isUnit_mk'_iff Ap P s t, hst]
    exact Units.isUnit _
  -- `a * t = π ^ i * s` in `A_P`
  have hAp : algebraMap A Ap (a * t) = algebraMap A Ap (π ^ i * s) := by
    have h1 : algebraMap A Ap a = algebraMap A Ap π ^ i * ((u⁻¹ : Apˣ) : Ap) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [map_mul, map_mul, map_pow, h1, ← hst, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨⟨h, hh⟩, hh'⟩ := (IsLocalization.eq_iff_exists P.primeCompl Ap).mp hAp
  simp only at hh'
  refine ⟨(i : ℤ) - k, h * s, h * t, P.primeCompl.mul_mem hh hs,
    P.primeCompl.mul_mem hh t.2, ?_⟩
  -- transport to `L`
  have key : algebraMap A L (h * t) * c * algebraMap A L π ^ k =
      algebraMap A L (h * s) * algebraMap A L π ^ i := by
    rw [mul_assoc, ha, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    linear_combination hh'
  set U := awayUnit L π
  rw [← Units.mul_left_inj (U ^ k), mul_assoc (algebraMap A L (h * s)), ← Units.val_mul,
    ← zpow_natCast U k, ← zpow_add, sub_add_cancel, zpow_natCast, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_awayUnit, key]

/-- **Uniqueness of the order.** If `π` is a non-zero-divisor and not a unit of `A`, then
`π ^ n * u = π ^ m * v` in `A[1/π]` with units `u, v` of `A` forces `n = m`. -/
theorem zpow_injective (π : A) [IsLocalization.Away π L] (hπ : π ∈ nonZeroDivisors A)
    (hnu : ¬ IsUnit π) {n m : ℤ} {u v : Aˣ}
    (h : ((awayUnit L π ^ n : Lˣ) : L) * algebraMap A L u =
      ((awayUnit L π ^ m : Lˣ) : L) * algebraMap A L v) : n = m := by
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors hπ)
  have main : ∀ {n m : ℤ} {u v : Aˣ}, m ≤ n →
      ((awayUnit L π ^ n : Lˣ) : L) * algebraMap A L u =
        ((awayUnit L π ^ m : Lˣ) : L) * algebraMap A L v → n = m := by
    intro n m u v hmn h
    obtain ⟨k, rfl⟩ := Int.le.dest hmn
    rw [zpow_add, zpow_natCast, Units.val_mul, mul_assoc, Units.mul_right_inj] at h
    rw [Units.val_pow_eq_pow_val, coe_awayUnit, ← map_pow, ← map_mul] at h
    have h' := hinj h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · exfalso
      apply hnu
      apply isUnit_of_dvd_unit _ v.isUnit
      rw [← h']
      exact Dvd.dvd.mul_right (dvd_pow_self π hk.ne') _
  rcases le_total m n with hmn | hnm
  · exact main hmn h
  · exact (main hnm h.symm).symm

end Order

section Smooth

variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- Let `A` be a smooth algebra over a discrete valuation ring `R` with uniformizer `π`, and `P` a
prime of `A` containing `π`. Then the localization `A_P` is a domain in which `π` is prime:
`A_P / π A_P` is a localization of the fibre ring `κ ⊗[R] A`, which is smooth over the
residue field `κ`. -/
theorem isDomain_and_prime_of_smooth {π : R} (hπ : Irreducible π) (P : Ideal A) [P.IsPrime]
    (hπP : algebraMap R A π ∈ P) (Ap : Type u) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.AtPrime Ap P] :
    IsDomain Ap ∧ Prime (algebraMap A Ap (algebraMap R A π)) := by
  have hdom : IsDomain Ap :=
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      R A P Ap).1
  refine ⟨hdom, ?_⟩
  -- reduce to the standard localization
  let AP := Localization.AtPrime P
  have hdomP : IsDomain AP :=
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      R A P AP).1
  let e : Ap ≃ₐ[A] AP := IsLocalization.algEquiv P.primeCompl Ap AP
  rw [← MulEquiv.prime_iff e, AlgEquiv.commutes]
  -- the prime of `R` below `P` is the maximal ideal
  set p := P.comap (algebraMap R A) with hp
  have hπp : π ∈ p := hπP
  have hpm : p = maximalIdeal R := by
    have hne : p ≠ ⊥ := fun h => hπ.ne_zero (by rw [h] at hπp; exact (Ideal.mem_bot).mp hπp)
    exact IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hne inferInstance)
  -- the fibre localization is a domain
  obtain ⟨q, hqp, hq⟩ := FibreLocalDomain.exists_fiber_prime (A := R) P
  have hloc : IsDomain (Localization.AtPrime q) :=
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      p.ResidueField (p.Fiber A) q (Localization.AtPrime q)).1
  have e₂ := Ideal.Fiber.algEquivAux₂ p q
  have hD₀ := e₂.symm.toMulEquiv.isDomain
  have key : ∀ (r : Ideal A) [r.IsPrime], r = P →
      IsDomain (Localization.AtPrime r ⧸
        (p.map (algebraMap R A)).map (algebraMap A (Localization.AtPrime r))) →
      IsDomain (AP ⧸ (p.map (algebraMap R A)).map (algebraMap A AP)) := by
    rintro r _ rfl h
    exact h
  have hD₁ := key _ hq hD₀
  have hI : (p.map (algebraMap R A)).map (algebraMap A AP) =
      Ideal.span {algebraMap A AP (algebraMap R A π)} := by
    rw [hpm, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton]
  rw [hI] at hD₁
  have hprime := (Ideal.Quotient.isDomain_iff_prime _).mp hD₁
  -- `π` is nonzero in `A_P` by flatness
  have hne : algebraMap A AP (algebraMap R A π) ≠ 0 := by
    have : Module.Flat R AP := Module.Flat.trans R A AP
    have hreg : IsSMulRegular AP π :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
    intro h0
    have h1 : π • (1 : AP) = π • (0 : AP) := by
      rw [smul_zero, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply R A AP, h0]
    exact one_ne_zero (hreg h1)
  exact (Ideal.span_singleton_prime hne).mp hprime

end Smooth

end Langlands.CommutativeAlgebra.UniformizerUnitOrder
