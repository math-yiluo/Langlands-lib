import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionVanishing

/-! # The local orders of the conductor ideal and its absolute norm -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function IsDedekindDomain
open Langlands.Global
open scoped NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The exponent of the prime of a finite place `v` in an ideal of `𝓞 K`. -/
def idealOrder (𝔄 : Ideal (𝓞 K)) (v : FinitePlace K) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk 𝔄).factors

theorem le_pow_idealOrder {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (v : FinitePlace K) :
    𝔄 ≤ v.asIdeal ^ idealOrder 𝔄 v := by
  rw [← Ideal.dvd_iff_le, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔄)
    v.associates_irreducible).mpr le_rfl

theorem not_le_pow_succ_idealOrder {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (v : FinitePlace K) :
    ¬ 𝔄 ≤ v.asIdeal ^ (idealOrder 𝔄 v + 1) := by
  rw [← Ideal.dvd_iff_le, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
    Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔄) v.associates_irreducible]
  unfold idealOrder
  omega

/-- Every element of `𝔄` has `v`-adic valuation at most `exp (-e_v)`. -/
theorem intValuation_le_of_mem {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (v : FinitePlace K) {a : 𝓞 K}
    (ha : a ∈ 𝔄) : v.intValuation a ≤ WithZero.exp (-(idealOrder 𝔄 v : ℤ)) :=
  (v.intValuation_le_pow_iff_mem a _).mpr (le_pow_idealOrder h𝔄 v ha)

/-- Some element of `𝔄` has `v`-adic valuation exactly `exp (-e_v)`. -/
theorem exists_intValuation_eq {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (v : FinitePlace K) :
    ∃ a ∈ 𝔄, v.intValuation a = WithZero.exp (-(idealOrder 𝔄 v : ℤ)) := by
  obtain ⟨a, ha, hna⟩ := Set.not_subset.mp (not_le_pow_succ_idealOrder h𝔄 v)
  refine ⟨a, ha, le_antisymm (intValuation_le_of_mem h𝔄 v ha) ?_⟩
  have hlt : ¬ v.intValuation a ≤ WithZero.exp (-((idealOrder 𝔄 v + 1 : ℕ) : ℤ)) :=
    fun h => hna ((v.intValuation_le_pow_iff_mem a _).mp h)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hlt (by rw [map_zero]; exact zero_le)
  rw [v.intValuation_if_neg ha0] at hlt ⊢
  rw [WithZero.exp_le_exp] at hlt ⊢
  push_cast at hlt
  omega

theorem one_le_idealOrder {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) {v : FinitePlace K}
    (hv : 𝔄 ≤ v.asIdeal) : 1 ≤ idealOrder 𝔄 v := by
  have h : 𝔄 ≤ v.asIdeal ^ 1 := by rwa [pow_one]
  rw [← Ideal.dvd_iff_le, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
    Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔄) v.associates_irreducible] at h
  exact h

theorem idealOrder_eq_zero {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) {v : FinitePlace K}
    (hv : ¬ 𝔄 ≤ v.asIdeal) : idealOrder 𝔄 v = 0 := by
  by_contra h
  apply hv
  have h1 : 1 ≤ idealOrder 𝔄 v := Nat.one_le_iff_ne_zero.mpr h
  exact (le_pow_idealOrder h𝔄 v).trans (Ideal.pow_le_self (by omega))

/-- **The absolute norm of `𝔄`.** If the primes dividing `𝔄` are those of `S`, then
`N(𝔄) = ∏_{v ∈ S} N(v)^{e_v}`. -/
theorem absNorm_eq_prod_idealOrder {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥)
    {S : Finset (FinitePlace K)} (hS : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal) :
    Ideal.absNorm 𝔄 = ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ idealOrder 𝔄 v := by
  have hsub : mulSupport (fun v : FinitePlace K => v.maxPowDividing 𝔄) ⊆ (S : Set _) := by
    intro v hv
    by_contra hvS
    apply hv
    change v.asIdeal ^ idealOrder 𝔄 v = 1
    rw [idealOrder_eq_zero h𝔄 (fun h => hvS ((hS v).mpr h)), pow_zero]
  have hsub' : mulSupport (fun v : FinitePlace K => Ideal.absNorm v.asIdeal ^ idealOrder 𝔄 v) ⊆
      (S : Set _) := by
    intro v hv
    by_contra hvS
    apply hv
    change Ideal.absNorm v.asIdeal ^ idealOrder 𝔄 v = 1
    rw [idealOrder_eq_zero h𝔄 (fun h => hvS ((hS v).mpr h)), pow_zero]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization h𝔄]
  rw [map_finprod Ideal.absNorm (S.finite_toSet.subset hsub),
    ← finprod_eq_prod_of_mulSupport_subset _ hsub']
  refine finprod_congr fun v => ?_
  change Ideal.absNorm (v.asIdeal ^ idealOrder 𝔄 v) = _
  rw [map_pow]

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
