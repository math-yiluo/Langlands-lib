import Langlands.Endoscopy.Weighted.FiniteExceptions
import Langlands.Endoscopy.Weighted.LocalDegreeBound
import Langlands.Galois.CyclotomicTwist
import Langlands.Galois.FinitePlaceResidueCharacteristic

/-! # Uniform finite exclusion for local degree bounds and rational scales -/

namespace Langlands.Endoscopy.Weighted

open Langlands.Global Langlands.Global.CompletionPadic Langlands.GaloisRepresentation
open IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

universe u

variable {k : Type u} [Field k] [NumberField k]

private theorem finite_residuePrime_mem (P : Finset ℕ) :
    {v : FinitePlace k | residuePrime v ∈ P}.Finite := by
  have h := (P.filter Nat.Prime).finite_toSet.biUnion
    (t := fun p => {v : FinitePlace k | residueCharacteristic v = p})
    fun p hp => finite_setOf_residueCharacteristic_eq k (Finset.mem_filter.mp hp).2.ne_zero
  refine h.subset fun v hv => ?_
  exact Set.mem_iUnion₂.mpr ⟨residuePrime v, Finset.mem_filter.mpr ⟨hv, (residuePrime_fact v).out⟩,
    residueCharacteristic_eq_residuePrime v⟩

private theorem valued_intCast_eq_one (v : FinitePlace k) (z : ℤ) (hz : z ≠ 0)
    (hp : residuePrime v ∉ z.natAbs.primeFactors) :
    Valued.v (z : v.adicCompletion k) = 1 := by
  rw [← map_intCast (algebraMap k (v.adicCompletion k))]
  change Valued.v ((z : k) : v.adicCompletion k) = 1
  rw [valuedAdicCompletion_eq_valuation', ← map_intCast (algebraMap (𝓞 k) k), valuation_of_algebraMap,
    intValuation_eq_one_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_intCast,
    CharP.intCast_eq_zero_iff (𝓞 k ⧸ v.asIdeal) (residueCharacteristic v),
    residueCharacteristic_eq_residuePrime, Int.natCast_dvd]
  exact fun hd => hp ((residuePrime_fact v).out.mem_primeFactors hd (Int.natAbs_ne_zero.mpr hz))

private theorem scaleUnit_of_avoids_support (v : FinitePlace k) (b : ℚ) (hb : b ≠ 0)
    (hp : residuePrime v ∉ b.num.natAbs.primeFactors ∪ b.den.primeFactors) :
    IsScaleUnit v b := by
  rw [Finset.mem_union, not_or] at hp
  have hnum := valued_intCast_eq_one v b.num (Rat.num_ne_zero.mpr hb) hp.1
  have hden := valued_intCast_eq_one v (b.den : ℤ) (by exact_mod_cast b.den_ne_zero)
    (by simpa only [Int.natAbs_natCast] using hp.2)
  rw [Int.cast_natCast] at hden
  have h : Valued.v (algebraMap ℚ (v.adicCompletion k) b) = 1 := by
    rw [← b.num_div_den, map_div₀, map_intCast, map_natCast, map_div₀, hnum, hden, div_one]
  let x : v.adicCompletionIntegers k := ⟨_, (mem_adicCompletionIntegers _ _ _).mpr h.le⟩
  have hx : IsUnit x := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h
  exact ⟨hx.unit, rfl⟩

/-- Outside the prescribed exceptional fibres all degree and scale conditions hold together. -/
theorem uniformFiniteException : UniformFiniteExceptionStatement.{u} := by
  classical
  intro k _ _ S₀ N scales B hzero
  let P := excludedPrimes k N scales B
  have hf := finite_residuePrime_mem (k := k) P
  let S := S₀ ∪ hf.toFinset
  have hS (v : FinitePlace k) : v ∈ S ↔ v ∈ S₀ ∨ residuePrime v ∈ P := by
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨S, Finset.subset_union_left, hS, ?_⟩
  intro v hv
  have hp : residuePrime v ∉ P := fun h => hv ((hS v).mpr (.inr h))
  have hcut : primeCutoff k N B < residuePrime v := by
    refine lt_of_not_ge fun h => hp (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ?_)))
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), (residuePrime_fact v).out⟩
  obtain ⟨hB, h5, hN⟩ := (max_lt_iff.mp hcut).imp_right max_lt_iff.mp
  refine ⟨hB, h5, ?_, ?_⟩
  · intro n hn
    have hle : n ≤ N.sup id := Finset.le_sup (f := id) hn
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul hle (localDegreeBound k v)) 1) hN
  · intro b hb
    apply scaleUnit_of_avoids_support v b (fun h => hzero (h ▸ hb))
    exact fun h => hp (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)))

end Langlands.Endoscopy.Weighted
