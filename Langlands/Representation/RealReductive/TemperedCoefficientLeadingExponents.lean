import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement

/-! # The real parts of tempered coefficient exponents

The strict `Lᵖ` inequalities for all `p > 2` imply the closed-chamber inequality at
`p = 2` by a right-hand limit. A bound on the function deals with central directions.
A leading exponent with the greatest number of zero rays gives a uniform negative
bound on the remaining rays for exponents whose real parts vanish on those same rays.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Langlands.RealReductive.CoefficientExpansion

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private theorem rho_eq_zero_of_positiveRoots_vanish (H : P.splitPart)
    (hH : ∀ α ∈ P.positiveRoots, α H = 0) : P.rho H = 0 := by
  classical
  let total : Module.Dual ℝ P.splitPart → Module.Dual ℝ P.splitPart :=
    fun α => ∑ᶠ (_ : α ∈ P.positiveRoots), (Module.finrank ℝ (P.rootSpace α) : ℝ) • α
  change (((1 / 2 : ℝ) • ∑ᶠ α, total α) : Module.Dual ℝ P.splitPart) H = 0
  rw [LinearMap.smul_apply]
  suffices (∑ᶠ α, total α) H = 0 by rw [this, smul_zero]
  by_cases hfin : (Function.support total).Finite
  · let evaluation : Module.Dual ℝ P.splitPart →+ ℝ :=
      (LinearMap.applyₗ' ℝ (M := P.splitPart) (M₂ := ℝ) H).toAddMonoidHom
    change evaluation (∑ᶠ α, total α) = 0
    rw [map_finsum evaluation hfin]
    suffices (fun α => evaluation (total α)) = (fun _ => 0) by rw [this, finsum_zero]
    ext α
    simp only [total, finsum_eq_dif]
    by_cases hα : α ∈ P.positiveRoots
    · simp [evaluation, hα, hH α hα]
    · simp [evaluation, hα]
  · rw [finsum_of_infinite_support hfin, LinearMap.zero_apply]

private theorem nonneg_of_mem_positiveRootMonoid {H : P.splitPart}
    (hH : H ∈ P.closedPositiveChamber) {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ AddSubmonoid.closure P.positiveRoots) : 0 ≤ α H := by
  induction hα using AddSubmonoid.closure_induction with
  | mem β hβ => exact hH β hβ
  | zero => simp
  | add β γ _ _ hβ hγ => exact add_nonneg hβ hγ

private theorem exists_leadingExponent_re_ge {X : Type*} {E : CoefficientExpansion P X}
    (hfinite : E.HasFiniteLeadingExponents) {ν : P.ComplexDual} (hν : ν ∈ E.exponents) :
    ∃ ξ ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re ≤ (ξ H).re := by
  obtain ⟨ξ, hξ, η, hη, rfl⟩ := hfinite.2 ν hν
  refine ⟨ξ, hξ, fun H hH => ?_⟩
  change ((ξ H) - Complex.ofReal (η H)).re ≤ (ξ H).re
  simp only [Complex.sub_re, Complex.ofReal_re]
  exact sub_le_self _ (nonneg_of_mem_positiveRootMonoid hH hη)

/-- Every exponent of a bounded coefficient satisfying the `Lᵖ` criterion for all `p > 2`
has nonpositive real part on the closed positive chamber. -/
theorem real_nonpos_of_memLp_gt_two
    {E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)} {f : G → ℂ}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hfinite : E.HasFiniteLeadingExponents) (hgrowth : E.GrowthCriterion f)
    (hintegrable : E.IntegrabilityCriterion f)
    (hχ : ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      ∀ (a : R.splitComponent) (g : G), f ((a : G) * g) = (χ a : ℂ) * f g)
    (hbounded : ∃ C : ℝ, 0 < C ∧ ∀ g, ‖f g‖ ≤ C)
    (hLp : ∀ p : ℝ, 2 < p → MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ)
    {ν : P.ComplexDual} (hν : ν ∈ E.exponents)
    {H : P.splitPart} (hH : H ∈ P.closedPositiveChamber) : (ν H).re ≤ 0 := by
  obtain ⟨ξ, hξ, hle⟩ := exists_leadingExponent_re_ge hfinite hν
  apply (hle H hH).trans
  by_cases hnoncentral : ∃ α ∈ P.positiveRoots, 0 < α H
  · have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have hcont : ContinuousAt (fun p : ℝ => (1 - 2 / p) * P.rho H) 2 := by
      fun_prop
    have hlim : Tendsto (fun p : ℝ => (1 - 2 / p) * P.rho H) (𝓝[>] 2) (𝓝 0) := by
      convert hcont.continuousWithinAt.tendsto using 2
      norm_num
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin (a := (2 : ℝ)) (s := Set.Ioi 2)] with p hp
    exact ((hintegrable hχ p (by linarith [Set.mem_Ioi.mp hp]) μ inferInstance).1
      (hLp p hp) ξ hξ H hH hnoncentral).le
  · have hρ : P.rho H = 0 :=
      rho_eq_zero_of_positiveRoots_vanish H fun α hα =>
        le_antisymm (le_of_not_gt fun hpos => hnoncentral ⟨α, hα, hpos⟩) (hH α hα)
    obtain ⟨C, hC, hCbound⟩ := hbounded
    have hg := (hgrowth 0).2 (by
      refine ⟨C, 0, hC, ?_⟩
      intro T _ k₁ k₂
      simpa using hCbound ((k₁ : G) * (P.splitPartExp T : G) * (k₂ : G)))
    simpa [hρ] using hg ξ hξ H hH

/-- Choose a leading exponent with the largest zero set on a finite family of closed-chamber
rays. All exponents with real part zero on those rays have a common strictly negative upper
bound on the remaining rays. -/
theorem exists_leadingExponent_strict_off_zero_rays {X ι : Type*} [Fintype ι]
    {E : CoefficientExpansion P X} (ray : ι → P.splitPart)
    (hray : ∀ i, ray i ∈ P.closedPositiveChamber) (hfinite : E.HasFiniteLeadingExponents)
    (hne : E.exponents.Nonempty)
    (hnonpos : ∀ ν ∈ E.leadingExponents, ∀ i, (ν (ray i)).re ≤ 0) :
    ∃ ξ ∈ E.leadingExponents, ∃ ε : ℝ, 0 < ε ∧
      ∀ ν ∈ E.exponents, (∀ i, (ξ (ray i)).re = 0 → (ν (ray i)).re = 0) →
        ∀ i, (ξ (ray i)).re ≠ 0 → (ν (ray i)).re ≤ -ε := by
  classical
  let leading := hfinite.1.toFinset
  have mem_leading {ν : P.ComplexDual} : ν ∈ leading ↔ ν ∈ E.leadingExponents :=
    hfinite.1.mem_toFinset
  let zeroRays (ν : P.ComplexDual) := Finset.univ.filter fun i => (ν (ray i)).re = 0
  have mem_zeroRays (ν : P.ComplexDual) (i : ι) :
      i ∈ zeroRays ν ↔ (ν (ray i)).re = 0 := by simp [zeroRays]
  obtain ⟨ν, hν⟩ := hne
  obtain ⟨μ, hμ, _⟩ := exists_leadingExponent_re_ge hfinite hν
  obtain ⟨ξ, hξ, hmax⟩ := leading.exists_max_image (fun ν => (zeroRays ν).card)
    ⟨μ, mem_leading.mpr hμ⟩
  let pairs := (leading ×ˢ Finset.univ).filter fun (ν, i) =>
    zeroRays ξ ⊆ zeroRays ν ∧ i ∉ zeroRays ξ
  have neg_of_mem (pair : P.ComplexDual × ι) (hpair : pair ∈ pairs) :
      (pair.1 (ray pair.2)).re < 0 := by
    obtain ⟨hleading, hsub, hi⟩ := Finset.mem_filter.mp hpair
    have hμ : pair.1 ∈ leading := (Finset.mem_product.mp hleading).1
    have heq := Finset.eq_of_subset_of_card_le hsub (hmax pair.1 hμ)
    refine lt_of_le_of_ne (hnonpos pair.1 (mem_leading.mp hμ) pair.2) fun hz => ?_
    apply hi
    rw [heq]
    exact (mem_zeroRays pair.1 pair.2).mpr hz
  have uniform : ∃ ε : ℝ, 0 < ε ∧ ∀ pair ∈ pairs, (pair.1 (ray pair.2)).re ≤ -ε := by
    by_cases hp : pairs.Nonempty
    · obtain ⟨pair, hpair, hmax⟩ := pairs.exists_max_image
        (fun (ν, i) => (ν (ray i)).re) hp
      exact ⟨-((pair.1 (ray pair.2)).re), neg_pos.mpr (neg_of_mem pair hpair),
        fun other hother => by simpa using hmax other hother⟩
    · exact ⟨1, zero_lt_one, fun pair hpair => (hp ⟨pair, hpair⟩).elim⟩
  obtain ⟨ε, hε, hbound⟩ := uniform
  refine ⟨ξ, mem_leading.mp hξ, ε, hε, fun ν hν hzero i hi => ?_⟩
  obtain ⟨μ, hμ, hle⟩ := exists_leadingExponent_re_ge hfinite hν
  have hsub : zeroRays ξ ⊆ zeroRays μ := by
    intro j hj
    have hz := hzero j ((mem_zeroRays ξ j).mp hj)
    have hle' := hle (ray j) (hray j)
    rw [hz] at hle'
    exact (mem_zeroRays μ j).mpr (le_antisymm (hnonpos μ hμ j) hle')
  have hpair : (μ, i) ∈ pairs := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨mem_leading.mpr hμ, Finset.mem_univ _⟩, hsub,
      fun hmem => hi ((mem_zeroRays ξ i).mp hmem)⟩
  exact (hle (ray i) (hray i)).trans (hbound (μ, i) hpair)

end Langlands.RealReductive.CoefficientExpansion
