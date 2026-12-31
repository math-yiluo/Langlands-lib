import Langlands.Representation.CuspidalInduction.SignRank

/-! Every point of the affine span of a cell belongs to the closure of
a cell with exactly the same affine span. Along a short segment toward
the original point, a vanishing cut must vanish at both ends. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ Φ : Set (P →ᵃ[ℝ] ℝ)} {x y : P}

omit [FiniteDimensional ℝ V] in
theorem wall_zero {ψ : P →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) (z : ψ x = 0)
    (hy : y ∈ affineSpan ℝ (facet Ψ x)) : ψ y = 0 := by
  have hv : y -ᵥ x ∈ vectorSpan ℝ (facet Ψ x) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ _ (mem_facet_self _ _))
  have h := LinearMap.mem_ker.mp (span_wall ψ hψ z hv)
  rwa [AffineMap.linear_apply_vsub,vsub_eq_sub,z,sub_zero] at h

omit [FiniteDimensional ℝ V] in
theorem in_plane (near : ∀ᶠ z in 𝓝 x, x ∈ facetClosure Ψ z)
    (walls : ∀ ψ ∈ Ψ, ψ x = 0 → ψ y = 0) :
    y ∈ affineSpan ℝ (facet Ψ x) := by
  have lim : Tendsto (fun t : ℝ => lineMap x y t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := x) (q := y)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨t,h,ht⟩ := ((lim.eventually near).and eventually_mem_nhdsWithin).exists
  have hm : lineMap x y t ∈ facet Ψ x := by
    intro ψ hψ
    rcases h ψ hψ with z|e
    · have h₀ := sign_eq_zero_iff.mp z
      rw [apply_lineMap,h₀,walls ψ hψ h₀,lineMap_same_apply]
    exact e
  have e := lineMap_mem t⁻¹ (subset_affineSpan ℝ _ (mem_facet_self Ψ x))
    (subset_affineSpan ℝ _ hm)
  rwa [lineMap_lineMap_right,inv_mul_cancel₀ (show (0:ℝ) < t from ht).ne',lineMap_apply_one] at e

omit [FiniteDimensional ℝ V] in
theorem plane_le (near : ∀ᶠ z in 𝓝 x, x ∈ facetClosure Ψ z)
    (walls : ∀ ψ ∈ Ψ, ψ x = 0 → ψ y = 0) :
    affineSpan ℝ (facet Ψ y) ≤ affineSpan ℝ (facet Ψ x) := by
  apply affineSpan_le.mpr
  intro z hz
  apply in_plane near
  intro ψ hψ zero
  exact sign_eq_zero_iff.mp ((hz ψ hψ).symm.trans (sign_eq_zero_iff.mpr (walls ψ hψ zero)))

omit [FiniteDimensional ℝ V] in
theorem full_through (near : ∀ a, ∀ᶠ z in 𝓝 a, a ∈ facetClosure Ψ z)
    (hy : y ∈ affineSpan ℝ (facet Ψ x)) :
    ∃ c, y ∈ facetClosure Ψ c ∧ affineSpan ℝ (facet Ψ c) = affineSpan ℝ (facet Ψ x) := by
  have lim : Tendsto (fun t : ℝ => lineMap y x t) (𝓝[>] 0) (𝓝 y) := by
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := y) (q := x)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨t,h,ht⟩ := ((lim.eventually (near y)).and eventually_mem_nhdsWithin).exists
  refine ⟨_,h,le_antisymm (plane_le (near x) ?_) (plane_le (near _) ?_)⟩
  · intro ψ hψ z
    rw [apply_lineMap,wall_zero hψ z hy,z,lineMap_same_apply]
  intro ψ hψ z
  have zero := sign_eq_zero_iff.mp ((h ψ hψ).elim id
    (fun e => e.trans (sign_eq_zero_iff.mpr z)))
  rw [apply_lineMap,lineMap_apply_ring',zero] at z
  exact (mul_eq_zero.mp (by simpa [mul_comm] using z : t * ψ x = 0)).resolve_left
    (show (0:ℝ) < t from ht).ne'

end CuspidalInduction.CutSpace
