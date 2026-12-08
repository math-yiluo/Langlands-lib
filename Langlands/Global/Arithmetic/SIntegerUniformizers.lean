import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Prescribed orders outside `S` when the ring of `S`-integers is principal

Let `R` be a Dedekind domain with fraction field `K` and `S` a set of height-one primes of `R`.
If the ring of `S`-integers `S.integer K` is a principal ideal ring, then every prime `v ∉ S`
has an `S`-uniformizer: an element of `K` of `v`-adic valuation `exp (-1)` that is a unit at
every other prime outside `S` (`exists_sUniformizer`). The generator of the ideal of
`S`-integers of positive `v`-order is such an element. Products of powers of these elements
realize every finitely supported family of orders at the primes outside `S`
(`exists_valuation_eq_exp`).
-/

namespace Langlands.Global.Arithmetic.SIntegerUniformizers

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)}

/-- For `v ∉ S`, the ideal of `S`-integers of positive `v`-order. -/
def placeIdeal (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (hv : v ∉ S) : Ideal (S.integer K) where
  carrier := {x | v.valuation K (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v.valuation K ((x : K) + (y : K)) < 1
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  zero_mem' := by
    change v.valuation K (0 : K) < 1
    simp
  smul_mem' c x hx := by
    change v.valuation K ((c : K) * (x : K)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Set.integer_valuation_le_one S K c hv)) hx

theorem mem_placeIdeal_iff {v : HeightOneSpectrum R} (hv : v ∉ S) (x : S.integer K) :
    x ∈ placeIdeal S K v hv ↔ v.valuation K (x : K) < 1 :=
  Iff.rfl

/-- If the ring of `S`-integers is principal, then every prime `v ∉ S` has an element of
`v`-adic valuation `exp (-1)` that is a unit at every other prime outside `S`. -/
theorem exists_sUniformizer (hS : IsPrincipalIdealRing (S.integer K)) {v : HeightOneSpectrum R}
    (hv : v ∉ S) :
    ∃ π : K, v.valuation K π = exp (-1) ∧ ∀ w ∉ S, w ≠ v → w.valuation K π = 1 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (placeIdeal S K v hv)).principal
  have hgP : g ∈ placeIdeal S K v hv := by
    rw [hg]
    exact Submodule.mem_span_singleton_self g
  have hdiv : ∀ x : S.integer K, x ∈ placeIdeal S K v hv →
      ∃ c : S.integer K, (x : K) = (c : K) * (g : K) := by
    intro x hx
    rw [hg] at hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨c, by rw [← hc]; rfl⟩
  have hvg : v.valuation K (g : K) < 1 := hgP
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer' K
    obtain ⟨c, hc⟩ := hdiv ⟨algebraMap R K ϖ, (S.integer K).algebraMap_mem ϖ⟩ (by
      change v.valuation K (algebraMap R K ϖ) < 1
      rw [hϖ]
      exact exp_lt_one_iff.mpr (by norm_num))
    have hc1 : v.valuation K (c : K) ≤ 1 := Set.integer_valuation_le_one S K c hv
    have hprod : exp (-1 : ℤ) = v.valuation K (c : K) * v.valuation K (g : K) := by
      rw [← hϖ, ← map_mul]
      exact congrArg _ hc
    have hg0 : v.valuation K (g : K) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod
      exact exp_ne_zero hprod
    have hle : exp (-1 : ℤ) ≤ v.valuation K (g : K) := by
      rw [hprod]
      exact mul_le_of_le_one_left' hc1
    rw [← exp_log hg0] at hle hvg ⊢
    rw [exp_le_exp] at hle
    rw [exp_lt_one_iff] at hvg
    rw [exp_inj]
    omega
  · intro w hw hwv
    have hwg : w.valuation K (g : K) ≤ 1 := Set.integer_valuation_le_one S K g hw
    refine le_antisymm hwg (not_lt.mp fun hlt => ?_)
    have hne : ¬ v.asIdeal ≤ w.asIdeal := by
      intro hle
      exact hwv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)
    obtain ⟨z, hzv, hzw⟩ := IsConcreteLE.not_le_iff_exists.mp hne
    obtain ⟨c, hc⟩ := hdiv ⟨algebraMap R K z, (S.integer K).algebraMap_mem z⟩
      ((valuation_lt_one_iff_mem v z).mpr hzv)
    have hw1 : w.valuation K (algebraMap R K z) = 1 :=
      le_antisymm (w.valuation_le_one z) (not_lt.mp fun h => hzw ((w.valuation_lt_one_iff_mem z).mp h))
    have hc1 : w.valuation K (c : K) ≤ 1 := Set.integer_valuation_le_one S K c hw
    have hlt' : w.valuation K (algebraMap R K z) < 1 := by
      change w.valuation K ((⟨algebraMap R K z, (S.integer K).algebraMap_mem z⟩ :
        S.integer K) : K) < 1
      rw [hc, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hc1) hlt
    exact hlt'.ne hw1

/-- If the ring of `S`-integers is principal, every finitely supported family of orders at the
primes outside `S` is the family of orders of an element of `Kˣ`: there is `x` with
`w.valuation K x = exp (d w)` for every `w ∉ S`. -/
theorem exists_valuation_eq_exp (hS : IsPrincipalIdealRing (S.integer K))
    (d : HeightOneSpectrum R →₀ ℤ) :
    ∃ x : Kˣ, ∀ w ∉ S, w.valuation K (x : K) = exp (d w) := by
  classical
  have hπ : ∀ v : HeightOneSpectrum R, ∃ π : Kˣ, v ∉ S →
      v.valuation K (π : K) = exp (-1) ∧ ∀ w ∉ S, w ≠ v → w.valuation K (π : K) = 1 := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨1, fun h => (h hv).elim⟩
    · obtain ⟨π, hπv, hπw⟩ := exists_sUniformizer (K := K) hS hv
      have hπ0 : π ≠ 0 := by
        rintro rfl
        rw [map_zero] at hπv
        exact exp_ne_zero hπv.symm
      exact ⟨Units.mk0 π hπ0, fun _ => ⟨hπv, hπw⟩⟩
  choose π hπ using hπ
  refine ⟨∏ v ∈ d.support.filter (· ∉ S), π v ^ (-(d v)), fun w hw => ?_⟩
  rw [Units.coe_prod, map_prod]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  by_cases hwd : w ∈ d.support.filter (· ∉ S)
  · rw [Finset.prod_eq_single w]
    · rw [(hπ w hw).1, ← exp_zsmul, smul_eq_mul]
      congr 1
      ring
    · intro v hv hvw
      rw [(hπ v (Finset.mem_filter.mp hv).2).2 w hw (Ne.symm hvw), one_zpow]
    · intro h
      exact (h hwd).elim
  · have hdw : d w = 0 := by
      by_contra h
      exact hwd (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hw⟩)
    rw [hdw, exp_zero]
    refine Finset.prod_eq_one fun v hv => ?_
    have hvw : v ≠ w := fun h => hwd (h ▸ hv)
    rw [(hπ v (Finset.mem_filter.mp hv).2).2 w hw (Ne.symm hvw), one_zpow]

end Langlands.Global.Arithmetic.SIntegerUniformizers
