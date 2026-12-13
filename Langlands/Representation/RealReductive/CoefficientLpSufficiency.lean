import Langlands.Representation.RealReductive.SquareIntegrableChamberDecay
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable

/-! # Integrability from strict leading-exponent inequalities -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open RealReductiveGroup MeasureTheory
open scoped ENNReal
open private exists_pow_mul_exp_neg_bound from
  Langlands.Representation.RealReductive.CartanXiSquareIntegrability

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)} {f : G → ℂ}

/-- The shift that changes the strict `Lᵖ` inequalities to negativity off the centre. -/
def lpShift (p : ℝ) (ν : P.ComplexDual) : P.ComplexDual :=
  ν - ParabolicPair.ComplexDual.ofReal P ((1 - 2 / p) • P.rho)

theorem lpShift_re (p : ℝ) (ν : P.ComplexDual) (H : P.splitPart) :
    (lpShift p ν H).re = (ν H).re - (1 - 2 / p) * P.rho H := rfl

private theorem exists_lp_zeroChamber_bound (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hf : Continuous f) (hfin : E.HasFiniteLeadingExponents) (hg : E.GrowthCriterion f)
    {p : ℝ} (hneg : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
      (∃ α ∈ P.positiveRoots, 0 < α H) → (ν H).re < (1 - 2 / p) * P.rho H) :
    ∃ (C ε : ℝ) (N : ℕ), 0 < C ∧ 0 < ε ∧
      ∀ H ∈ P.zeroChamber, ∀ k₁ k₂ : R.maximalCompact,
        ‖f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G))‖ ≤
          C * (1 + R.cartanLength (P.splitPartExp H : G)) ^ N *
            Real.exp (-ε * P.simpleRootSum H - (2 / p) * P.rho H) := by
  by_cases hn : P.positiveRoots.Nonempty
  · obtain ⟨ε, hε, hgap⟩ := exists_simpleRootSum_gap hP hn (hfin.1.image (lpShift p)) (by
      rintro _ ⟨ν, hν, rfl⟩ H hH hpos
      rw [lpShift_re]
      exact sub_neg.mpr (hneg ν hν H hH hpos))
    obtain ⟨C, N, hC, hbound⟩ := (hg ((-ε) • P.simpleRootSum - (2 / p) • P.rho)).mp (by
      intro ν hν H hH
      have h := hgap _ (Set.mem_image_of_mem _ hν) H hH
      rw [lpShift_re] at h
      change _ ≤ -ε * P.simpleRootSum H - 2 / p * P.rho H
      linarith)
    exact ⟨C, ε, N, hC, hε, fun H hH => hbound H hH.1⟩
  · obtain ⟨B, hB⟩ := R.isCompact_maximalCompact.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 1 B, 1, 0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), zero_lt_one,
      fun H hH k₁ k₂ => ?_⟩
    have hz : H = 0 := by
      by_contra h
      obtain ⟨i, -⟩ := P.exists_simple_pos_of_mem_zeroChamber hR hH h
      exact hn ⟨_, i.property.1⟩
    subst H
    simpa [P.splitPartExp_zero] using (hB _ (k₁ * k₂).property).trans (le_max_right 1 _)

private theorem lp_power_bound {C ε δ p L S ρ Ξ a B : ℝ} {N q : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hp : 0 < p) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hS : δ * L ≤ S) (hΞ : Real.exp (-ρ) ≤ Ξ)
    (hb : a ≤ C * (1 + L) ^ N * Real.exp (-ε * S - (2 / p) * ρ))
    (hB : (1 + L) ^ q * Real.exp (-(ε * δ * p) * L) ≤ B) :
    a ^ p ≤ C ^ p * B * (Ξ ^ 2 * (1 + L) ^ (-((q : ℝ) - N * p))) := by
  have hL' : 0 < 1 + L := by positivity
  have hpow : ((1 + L) ^ N) ^ p = (1 + L) ^ q * (1 + L) ^ (-((q : ℝ) - N * p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL'.le, ← Real.rpow_natCast, ← Real.rpow_add hL']
    congr 1
    ring
  have he : (-ε * S - (2 / p) * ρ) * p ≤ -(ε * δ * p) * L + -ρ * 2 := by
    have ht : 2 / p * ρ * p = ρ * 2 := by field_simp
    linarith [mul_le_mul_of_nonneg_left hS (show 0 ≤ ε * p by positivity)]
  calc
    _ ≤ (C * (1 + L) ^ N * Real.exp (-ε * S - (2 / p) * ρ)) ^ p := Real.rpow_le_rpow ha hb hp.le
    _ = C ^ p * ((1 + L) ^ N) ^ p * Real.exp ((-ε * S - (2 / p) * ρ) * p) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity), Real.exp_mul]
    _ ≤ C ^ p * ((1 + L) ^ N) ^ p * Real.exp (-(ε * δ * p) * L + -ρ * 2) := by gcongr
    _ = C ^ p * ((1 + L) ^ q * Real.exp (-(ε * δ * p) * L)) *
        (Real.exp (-ρ) ^ 2 * (1 + L) ^ (-((q : ℝ) - N * p))) := by
      rw [hpow, Real.exp_add, Real.exp_mul (-ρ), Real.rpow_two]
      ring
    _ ≤ _ := by
      have : 0 ≤ B := le_trans (by positivity) hB
      gcongr

/-- The strict noncentral inequalities imply `Lᵖ` on the zero group for every `p > 0`. -/
theorem memLp_of_strict_leadingExponents (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hf : Continuous f) (hfin : E.HasFiniteLeadingExponents) (hg : E.GrowthCriterion f)
    {p : ℝ} (hp : 0 < p) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (hneg : ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
      (∃ α ∈ P.positiveRoots, 0 < α H) → (ν H).re < (1 - 2 / p) * P.rho H) :
    MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ := by
  have hfc : Continuous (fun g : R.zeroGroup => f (g : G)) := hf.comp continuous_subtype_val
  rw [← integrable_norm_rpow_iff hfc.aestronglyMeasurable (by simp [hp]) (by simp),
    ENNReal.toReal_ofReal hp.le]
  obtain ⟨C, ε, N, hC, hε, hb⟩ := exists_lp_zeroChamber_bound hR hP hf hfin hg hneg
  obtain ⟨δ, hδ, hS⟩ := P.exists_mul_cartanLength_le_simpleRootSum hR
  obtain ⟨r₀, hr⟩ := xiSquareWeightIntegrable (R := R) (P.minimalIwasawaCoordinates hP) μ hμ
  let q := ⌈r₀ + N * p⌉₊
  have hq : r₀ ≤ (q : ℝ) - N * p := le_sub_iff_add_le.mpr (Nat.le_ceil _)
  obtain ⟨B, -, hB⟩ := exists_pow_mul_exp_neg_bound q (mul_pos (mul_pos hε hδ) hp)
  refine ((hr _ hq).const_mul (C ^ p * B)).mono'
    (hfc.norm.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable ?_
  filter_upwards with g
  obtain ⟨H, hH, k₁, k₂, he⟩ := P.exists_zeroChamber_decomposition g hP
  let X : R.pSpace := ⟨P.splitLieInclusion H, R.mem_pSpace.mpr (P.dagger_eq H H.property)⟩
  have hL : R.cartanLength (g : G) = R.cartanLength (P.splitPartExp H : G) := by
    rw [he]
    exact R.cartanLength_mul_exp_mul k₁ k₂ X
  change ‖‖f (g : G)‖ ^ p‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hL, he,
    sphericalXi_mul_compact, sphericalXi_compact_mul]
  exact lp_power_bound hC hε hp (R.cartanLength_nonneg _) (norm_nonneg _) (hS H hH)
    (P.exp_neg_rho_le_sphericalXi hP hH.1) (hb H hH k₁ k₂) (hB _ (R.cartanLength_nonneg _))

end Langlands.RealReductive.CoefficientExpansion
