import Langlands.Representation.Archimedean.RealAdjointCompactDirections

/-! # Uniform bounds from estimates in nonnilpotent directions -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function LieAlgebra Module Set
open scoped Topology
open Langlands.Algebra

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A bound for regular points obtained by scaling directions near `y` by a
small real scalar and adding a small central vector. -/
def HasRealAdjointDirectionalBound (f : L → ℝ) (y : L) : Prop :=
  ∃ M : ℝ, ∀ᶠ p in 𝓝 (y, (0 : ℝ), (0 : L)), p.2.2 ∈ center ℝ L →
    IsRegular ℝ (p.2.2 + p.2.1 • p.1) → f (p.2.2 + p.2.1 • p.1) ≤ M

private theorem uniform_directional_bound {f : L → ℝ} {K : Set L} (hK : IsCompact K)
    (h : ∀ y ∈ K, HasRealAdjointDirectionalBound f y) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : L)), ∀ y ∈ K, p.2 ∈ center ℝ L →
      IsRegular ℝ (p.2 + p.1 • y) → f (p.2 + p.1 • y) ≤ M := by
  let P (s : Set L) := ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : L)), ∀ y ∈ s, p.2 ∈ center ℝ L →
    IsRegular ℝ (p.2 + p.1 • y) → f (p.2 + p.1 • y) ≤ M
  apply hK.induction_on (p := P)
  · exact ⟨0, Eventually.of_forall fun _ _ hy => False.elim hy⟩
  · rintro s t hst ⟨M, hM⟩
    exact ⟨M, hM.mono fun _ hp y hy => hp y (hst hy)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨max A B, ?_⟩
    filter_upwards [hA, hB] with p ha hb y hy hz hreg
    exact hy.elim (fun hs => (ha y hs hz hreg).trans (le_max_left _ _))
      (fun ht => (hb y ht hz hreg).trans (le_max_right _ _))
  · intro y hy
    obtain ⟨M, hM⟩ := h y hy
    rw [nhds_prod_eq] at hM
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hM
    exact ⟨u, nhdsWithin_le_nhds hu, M, mem_of_superset hv fun p hp z hz => huv (show (z, p) ∈ u ×ˢ v from ⟨hz, hp⟩)⟩

set_option maxHeartbeats 850000 in
/-- A bound on the center and directional estimates away from the adjoint
nilpotent set suffice for a uniform regular bound at zero. -/
theorem IsRealAdjointFlowInvariant.bounded_of_directional (hr : radical ℝ L = center ℝ L)
    {f : L → ℝ} (hf : IsRealAdjointFlowInvariant f)
    (hc : ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : L), z ∈ center ℝ L → f z ≤ A)
    (hd : ∀ y : L, ¬ IsNilpotent (ad ℝ L y) → HasRealAdjointDirectionalBound f y) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 (0 : L), IsRegular ℝ x → f x ≤ M := by
  let : IsKilling ℝ (L ⧸ center ℝ L) := isKilling_centerQuotient hr
  let C := casimirDerivedProjection (K := ℝ) (L := L)
  have hC : Continuous C := C.continuous_of_finiteDimensional
  obtain ⟨A, hA⟩ := hc
  obtain ⟨B, hB⟩ := uniform_directional_bound isCompact_adjointCompactDirections fun y hy =>
    hd y (not_isNilpotent_of_mem_adjointCompactDirections hr hy)
  rw [nhds_prod_eq] at hB
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hB
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
  have ht : Tendsto (fun x => 2 * ‖C x‖) (𝓝 (0 : L)) (𝓝 0) := by
    simpa using! (continuous_const.mul hC.norm : Continuous (fun x => 2 * ‖C x‖)).tendsto 0
  have hz : Tendsto (fun x => x - C x) (𝓝 (0 : L)) (𝓝 0) := by
    simpa using! (continuous_id.sub hC).tendsto 0
  refine ⟨max A B, ?_⟩
  filter_upwards [hA, ht.eventually (gt_mem_nhds hε), hz hv] with x hAx hεx hvx hreg
  have hcen : x - C x ∈ center ℝ L :=
    (centerQuotientLieHom_eq_zero_iff _).mp (by
      rw [map_sub, centerQuotientLieHom_casimirDerivedProjection, sub_self])
  by_cases hx : C x = 0
  · rw [hx, sub_zero] at hcen
    exact (hAx hcen).trans (le_max_left _ _)
  have hreg' : IsRegular ℝ (C x) := by
    rw [← realAdjointDiscriminant_ne_zero_iff, ← realAdjointDiscriminant_add_center hcen,
      sub_add_cancel, realAdjointDiscriminant_ne_zero_iff]
    exact hreg
  obtain ⟨y, hy, t, ht₀, htx, hΔ, heq⟩ := exists_adjointCompactDirection_of_regular hr hf hcen
    (casimirDerivedProjection_mem_derived x) hx hreg'
  have htu : t ∈ u := hsub (Metric.mem_ball.mpr (by
    rw [dist_zero_right, Real.norm_of_nonneg ht₀.le]
    exact htx.trans_lt hεx))
  have hr' : IsRegular ℝ (x - C x + t • y) := by
    rw [← realAdjointDiscriminant_ne_zero_iff, realAdjointDiscriminant_add_center hcen,
      hΔ, realAdjointDiscriminant_ne_zero_iff]
    exact hreg'
  rw [sub_add_cancel] at heq
  rw [← heq]
  exact (huv (show (t, x - C x) ∈ u ×ˢ v from ⟨htu, hvx⟩) y hy hcen hr').trans (le_max_right _ _)

end Langlands.Archimedean
