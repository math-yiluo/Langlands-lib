import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm

/-!
# Unit trace in an unramified fixed-place valuation ring
-/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped NumberField WithZero Valued Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

private theorem exists_isUnit_starTrace_of_unit_norm
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [StarRing R]
    {π : R} (hπ : π ≠ 0) (hgen : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (hπstar : star π = π)
    (hnorm : ∀ a : Rˣ, star (a : R) = a →
      ∃ u : Rˣ, star (u : R) * (a : R) * u = 1) :
    ∃ x : R, IsUnit (x + star x) := by
  let m := IsLocalRing.maximalIdeal R
  have hnonunit (x : R) : x ∈ m ↔ ¬ IsUnit x :=
    (IsLocalRing.mem_maximalIdeal x).trans mem_nonunits_iff
  have hπm : π ∈ m := by
    change π ∈ IsLocalRing.maximalIdeal R
    rw [hgen]
    exact Ideal.mem_span_singleton_self π
  have h1 : (1 : R) ∉ m := fun h => (hnonunit 1).mp h isUnit_one
  by_contra! htrace
  have ht (x : R) : x + star x ∈ m := (hnonunit _).mpr (htrace x)
  have htwo : 1 + 1 ∈ m := by simpa only [star_one] using ht 1
  have ha : IsUnit (1 + π) := by
    by_contra h
    have hs := m.sub_mem ((hnonunit _).mpr h) hπm
    exact h1 (by simpa only [add_sub_cancel_right] using hs)
  obtain ⟨a, ha⟩ := ha
  have hsa : star a = a := by
    apply Units.ext
    simp only [Units.coe_star, ha, star_add, star_one, hπstar]
  have hsai : star (↑(a⁻¹) : R) = ↑(a⁻¹) := by
    rw [← Units.coe_star_inv, hsa]
  obtain ⟨u, hu⟩ := hnorm a⁻¹ hsai
  let y : R := u
  have hyy : star y * y = 1 + π := by
    calc
      star y * y =
          (star y * (↑(a⁻¹) : R) * y) * (a : R) := by
        calc
          star y * y = (star y * y) * ((↑(a⁻¹) : R) * (a : R)) := by simp
          _ = _ := by ring
      _ = 1 + π := by
        change (star (u : R) * (↑(a⁻¹) : R) * (u : R)) * (a : R) = _
        rw [hu, one_mul, ha]
  have hsq : y * y + (1 + π) ∈ m := by
    have h := m.mul_mem_left y (ht y)
    rwa [mul_add, mul_comm y (star y), hyy] at h
  have hprod : (y - 1) * (y + 1) ∈ m := by
    convert m.sub_mem (m.sub_mem hsq hπm) htwo using 1
    ring
  have hprime : m.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have hy : y - 1 ∈ m := by
    rcases hprime.mem_or_mem hprod with h | h
    · exact h
    · convert m.sub_mem h htwo using 1
      ring
  change y - 1 ∈ IsLocalRing.maximalIdeal R at hy
  rw [hgen, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz⟩ := hy
  have hy : y = 1 + π * z := by linear_combination hz
  have hcancel : π * (1 - (z + star z + π * (z * star z))) = 0 := by
    rw [hy, star_add, star_mul, star_one, hπstar] at hyy
    linear_combination -hyy
  have heq : z + star z + π * (z * star z) = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hπ)).symm
  have h := m.add_mem (ht z) (m.mul_mem_right (z * star z) hπm)
  rw [heq] at h
  exact h1 h

section FixedPlace

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K] {p : HeightOneSpectrum (𝓞 ℚ)}
  (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q)

local notation "L" => adicCompletion K (Subtype.val q)
local notation "O" => adicCompletionIntegers K (Subtype.val q)

/-- In the unramified case, the integral fixed-place involution has a unit trace. -/
theorem exists_fixedPlace_unit_trace (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) :
    letI := fixedPlaceStar q e
    ∃ x : O, IsUnit (x + star x) := by
  let := fixedPlaceStar q e
  let v := q.1.under (𝓞 E)
  have : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective E (exp (-1 : ℤ))
  let b : L := FiniteExtension.completionMap v q.1 a
  have hb : (Valued.v b : ℤᵐ⁰) = exp (-1 : ℤ) := by
    dsimp only [b]
    rw [FiniteExtension.valuation_completionMap, he, pow_one, ha]
  let π : O := ⟨b, by
    change (Valued.v b : ℤᵐ⁰) ≤ 1
    rw [hb]
    exact le_of_lt (by simp)⟩
  have hπ : (Valued.v : Valuation L ℤᵐ⁰).IsUniformizer b := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (q.1.valuedAdicCompletion_surjective K)]
    exact hb
  refine exists_isUnit_starTrace_of_unit_norm
    (fun h => hπ.ne_zero (congrArg Subtype.val h))
    (Valuation.IsUniformizer.is_generator (π := π) hπ) ?_
    (fixedPlace_unit_normalization q e v he)
  exact Subtype.ext (completedConjTo_completionMap v q q e (cmConjugation E K).commutes a)

/-- A chosen integer whose trace under the unramified fixed-place conjugation is a unit. -/
noncomputable def fixedPlaceTraceElement (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) : O :=
  (exists_fixedPlace_unit_trace q e he).choose

theorem fixedPlaceTraceElement_isUnit (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) :
    letI := fixedPlaceStar q e
    IsUnit (fixedPlaceTraceElement q e he + star (fixedPlaceTraceElement q e he)) :=
  (exists_fixedPlace_unit_trace q e he).choose_spec

end FixedPlace

end Langlands.Shimura.KottwitzUnramified
