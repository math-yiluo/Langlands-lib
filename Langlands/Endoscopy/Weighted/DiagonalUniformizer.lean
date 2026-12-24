import Langlands.Endoscopy.Weighted.DiagonalFrobenius

/-! # Uniformizers and orders of expansion on the diagonal charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open PowerSeries

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

section
variable {A L : Type*} [CommRing A] [IsDedekindDomain A] [Field L]
    (f : A →+* PowerSeries L) (p : Ideal A) [p.IsMaximal] (t : A)
    (hp : ∀ a, a ∈ p ↔ constantCoeff (f a) = 0) (ht : f t = X)

include hp ht in
private theorem expansion_injective : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have he := (RingHom.ker_isPrime f).isMaximal h
  have heq : RingHom.ker f = p := he.eq_of_le Ideal.IsPrime.ne_top' (by
    intro a ha
    rw [hp, RingHom.mem_ker.mp ha, map_zero])
  have hmem : t ∈ RingHom.ker f := by rw [heq, hp, ht, constantCoeff_X]
  exact X_ne_zero (ht.symm.trans (RingHom.mem_ker.mp hmem))

include hp ht in
private theorem expansion_dvd_iff (a : A) (m : ℕ) :
    X ^ m ∣ f a ↔ a ∈ p ^ m := by
  let J : Ideal (PowerSeries L) := Ideal.span {X}
  have heq : J.comap f = p := by
    ext x
    rw [Ideal.mem_comap, hp, Ideal.mem_span_singleton, X_dvd_iff]
  have htmem : t ∈ p := by rw [hp, ht, constantCoeff_X]
  have hp0 : p ≠ ⊥ := by
    intro h
    have hzero := Ideal.mem_bot.mp (h ▸ htmem : t ∈ (⊥ : Ideal A))
    exact X_ne_zero (ht.symm.trans (by rw [hzero, map_zero]))
  have hle : p ^ m ≤ (J ^ m).comap f := by
    rw [← heq]
    exact Ideal.le_comap_pow f m
  obtain ⟨i, hi, hI⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime hp0 inferInstance) m).mp
    (Ideal.dvd_iff_le.mpr hle)
  have hI' := associated_iff_eq.mp hI
  have him : m ≤ i := by
    have h : t ^ i ∈ (J ^ m).comap f := by rw [hI']; exact Ideal.pow_mem_pow htmem i
    rw [Ideal.mem_comap, map_pow, ht, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, X_pow_dvd_iff] at h
    by_contra! hlt
    exact one_ne_zero ((coeff_X_pow_self i).symm.trans (h i hlt))
  have h : a ∈ (J ^ m).comap f ↔ a ∈ p ^ m := by rw [hI', le_antisymm hi him]
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h

end

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

/-- The parameter of the common affine line, as a function on the quotient. -/
def fixedParameter : P.deckFixed s := ⟨P.parameter s, P.rationalDeck_parameter s⟩

namespace FibrePoint
variable {P s} (o : P.FibrePoint s)

/-- Expansion of quotient functions along a chosen branch. -/
def baseSeries : P.deckFixed s →ₐ[k] PowerSeries K := o.series.comp (P.deckFixed s).val

theorem baseSeries_apply (a : P.deckFixed s) : o.baseSeries a = o.series a.val := rfl

@[simp] theorem baseSeries_parameter : o.baseSeries (P.fixedParameter s) = X :=
  o.series_parameter

@[simp] theorem constantCoeff_baseSeries (a : P.deckFixed s) :
    constantCoeff (o.baseSeries a) = o.fixedResidue a := o.constantCoeff_series _

theorem mem_place_iff_constantCoeff (a : P.rationalPatch s) :
    a ∈ o.place ↔ constantCoeff (o.series a) = 0 := by
  rw [o.constantCoeff_series]
  rfl

theorem mem_basePlace_iff_constantCoeff (a : P.deckFixed s) :
    a ∈ o.basePlace ↔ constantCoeff (o.baseSeries a) = 0 := by
  rw [o.constantCoeff_baseSeries, o.mem_basePlace]

theorem series_injective : Function.Injective o.series :=
  expansion_injective o.series.toRingHom o.place (P.parameter s)
    o.mem_place_iff_constantCoeff o.series_parameter

theorem baseSeries_injective : Function.Injective o.baseSeries :=
  o.series_injective.comp Subtype.val_injective

theorem series_dvd_iff (a : P.rationalPatch s) (m : ℕ) :
    X ^ m ∣ o.series a ↔ a ∈ o.place ^ m :=
  expansion_dvd_iff o.series.toRingHom o.place (P.parameter s)
    o.mem_place_iff_constantCoeff o.series_parameter a m

theorem baseSeries_dvd_iff (a : P.deckFixed s) (m : ℕ) :
    X ^ m ∣ o.baseSeries a ↔ a ∈ o.basePlace ^ m :=
  expansion_dvd_iff o.baseSeries.toRingHom o.basePlace (P.fixedParameter s)
    o.mem_basePlace_iff_constantCoeff o.baseSeries_parameter a m

omit [NeZero n] in
theorem fixedParameter_mem_basePlace : P.fixedParameter s ∈ o.basePlace := o.property

theorem fixedParameter_notMem_sq : P.fixedParameter s ∉ o.basePlace ^ 2 := by
  rw [← o.baseSeries_dvd_iff, o.baseSeries_parameter, X_pow_dvd_iff]
  intro h
  simpa using h 1 (by decide)

end FibrePoint
end Langlands.Endoscopy.Weighted.DiagonalPencil
