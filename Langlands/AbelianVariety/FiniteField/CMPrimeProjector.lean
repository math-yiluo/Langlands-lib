import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Projecting onto a single prime in the ring of integers modulo a prime -/

open NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

/-- Lift the idempotent isolating `w` in the Artinian quotient modulo `p`. -/
theorem exists_primeProjector {L : Type} [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ x : 𝓞 L, (p : 𝓞 L) ∣ x ^ 2 - x ∧
      ∀ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal →
        (x - 1 ∈ v.asIdeal ↔ v = w) := by
  let I := Ideal.span {(p : 𝓞 L)}
  let q := Ideal.Quotient.mk I
  have hp := (Fact.out : p.Prime).ne_zero
  have hI : I ≠ ⊥ := by simp [I, hp]
  let : Finite (𝓞 L ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  let : IsArtinianRing (𝓞 L ⧸ I) := isArtinian_of_finite
  let s := {P : PrimeSpectrum (𝓞 L ⧸ I) | P.asIdeal.comap q = w.asIdeal}
  have hs : IsClopen s := ⟨isClosed_discrete _, isOpen_discrete _⟩
  obtain ⟨e, he, hse⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hx : (p : 𝓞 L) ∣ x ^ 2 - x := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      pow_two, he.eq, sub_self]
  refine ⟨x, hx, fun v hv => ?_⟩
  have hle : I ≤ v.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  let P : PrimeSpectrum (𝓞 L ⧸ I) :=
    ⟨v.asIdeal.map q, Ideal.isPrime_map_quotientMk_of_isPrime hle⟩
  have hc : P.asIdeal.comap q = v.asIdeal := by
    change (v.asIdeal.map q).comap q = v.asIdeal
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle]
  have hiff : x ∉ v.asIdeal ↔ v = w := by
    rw [← hc]
    change P ∈ (PrimeSpectrum.basicOpen (q x) : Set (PrimeSpectrum (𝓞 L ⧸ I))) ↔ _
    rw [← hse]
    change P.asIdeal.comap q = w.asIdeal ↔ v = w
    rw [hc]
    exact ⟨fun h => HeightOneSpectrum.ext h, fun h => h ▸ rfl⟩
  rw [← hiff]
  constructor
  · intro hm h
    have h1 := v.asIdeal.sub_mem h hm
    rw [sub_sub_cancel] at h1
    exact v.isPrime.one_notMem h1
  · intro hn
    have hm : x * (x - 1) ∈ v.asIdeal := by
      rw [mul_sub, mul_one, ← pow_two]
      exact hle (Ideal.mem_span_singleton.mpr hx)
    exact (v.isPrime.mem_or_mem hm).resolve_left hn

end Langlands.AbelianVariety
