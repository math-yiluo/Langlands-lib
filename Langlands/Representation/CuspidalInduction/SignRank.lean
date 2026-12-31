import Langlands.Geometry.Building.FacetClosureLipschitz
import Langlands.Geometry.Building.FacetClosurePullback
import Langlands.Representation.CuspidalInduction.RankCompare

/-! Rank by the affine span of a sign cell. We use the arrangement
only through local incidence and linear inequalities. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ Φ : Set (P →ᵃ[ℝ] ℝ)} {x y : P}

def rank (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (facet Ψ x))

omit [FiniteDimensional ℝ V] in
theorem rank_map (e : P ≃ᵃ[ℝ] P) (he : e ∈ rootStabilizer Ψ) (x : P) :
    rank Ψ (e x) = rank Ψ x := by
  have eq : e.toAffineMap '' facet Ψ x = facet Ψ (e x) := by
    ext z
    obtain ⟨y,rfl⟩ := e.surjective z
    change e y ∈ e '' facet Ψ x ↔ _
    constructor
    · rintro ⟨w,hw,eq⟩
      obtain rfl := e.injective eq
      exact (facetRel_apply_iff he x w).mpr hw
    exact fun h => ⟨y,(facetRel_apply_iff he x y).mp h,rfl⟩
  unfold rank
  rw [← eq,← AffineMap.map_vectorSpan]
  exact e.linear.finrank_map_eq _

theorem rank_le (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P) :
    rank Ψ x ≤ Module.finrank ℝ V :=
  Submodule.finrank_le _

theorem vertex (h : rank Ψ x = 0) : (facet Ψ x).Subsingleton := by
  have e := Submodule.finrank_eq_zero.mp h
  intro a ha b hb
  have m := vsub_mem_vectorSpan ℝ ha hb
  rw [e,Submodule.mem_bot] at m
  exact vsub_eq_zero_iff_eq.mp m

omit [FiniteDimensional ℝ V] in
theorem closed_signs (near : ∀ᶠ z in 𝓝 x, x ∈ facetClosure Ψ z) :
    x ∈ closure (facet Ψ y) ↔ x ∈ facetClosure Ψ y := by
  constructor
  · intro hx
    obtain ⟨z,hz,hxz⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually near).exists
    rw [facetClosure_eq_of_facetRel (show facetRel Ψ y z from hz)]
    exact hxz
  intro hx
  have lim : Tendsto (fun t : ℝ => lineMap x y t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := x) (q := y)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact lineMap_mem_facet_of_mem_facetClosure hx ht.1 ht.2.le

omit [FiniteDimensional ℝ V] in
theorem span_wall (ψ : P →ᵃ[ℝ] ℝ) (hψ : ψ ∈ Ψ) (e : ψ x = 0) :
    vectorSpan ℝ (facet Ψ x) ≤ LinearMap.ker ψ.linear := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_facet_self Ψ x)]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  have w := sign_eq_zero_iff.mp ((hz ψ hψ).symm.trans (sign_eq_zero_iff.mpr e))
  rw [SetLike.mem_coe,LinearMap.mem_ker,AffineMap.linear_apply_vsub,vsub_eq_sub,w,e,sub_zero]

theorem lower (inc : x ∈ facetClosure Ψ y)
    (near : ∀ z, ∀ᶠ t in 𝓝 z, z ∈ facetClosure Ψ t) (high : rank Ψ y ≤ rank Ψ x) :
    facetRel Ψ x y := by
  have le : affineSpan ℝ (facet Ψ x) ≤ affineSpan ℝ (facet Ψ y) := by
    apply affineSpan_le.mpr
    intro z hz
    exact closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.closed_of_finiteDimensional _)
      ((closed_signs (near z)).mpr (facet_subset_facetClosure_iff.mpr inc hz))
  have d := AffineSubspace.direction_le le
  rw [direction_affineSpan,direction_affineSpan] at d
  have eq := Submodule.eq_of_le_of_finrank_le d high
  have v : y -ᵥ x ∈ vectorSpan ℝ (facet Ψ x) := by
    rw [eq,← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_facet_self _ _))
      (le (subset_affineSpan ℝ _ (mem_facet_self _ _)))
  intro ψ hψ
  rcases inc ψ hψ with zero | same
  · have hv := LinearMap.mem_ker.mp (span_wall ψ hψ (sign_eq_zero_iff.mp zero) v)
    rw [AffineMap.linear_apply_vsub,vsub_eq_sub,sub_eq_zero] at hv
    rw [hv]
  exact same

omit [FiniteDimensional ℝ V] in
theorem local_le (h : ∀ᶠ z in 𝓝 x, z ∈ facet Ψ x → z ∈ facet Φ x) :
    vectorSpan ℝ (facet Ψ x) ≤ vectorSpan ℝ (facet Φ x) := by
  have sub : facet Ψ x ⊆ affineSpan ℝ (facet Φ x) := by
    intro y hy
    have lim : Tendsto (fun t : ℝ => lineMap x y t) (𝓝[>] 0) (𝓝 x) := by
      simpa only [lineMap_apply_zero] using
        ((lineMap_continuous (p := x) (q := y)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,ht0,ht1⟩ := ((lim.eventually h).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have m := lineMap_mem_facet_of_mem_facetClosure
      (facet_subset_facetClosure Ψ y ((facetRel_equivalence _).symm hy)) ht0 ht1.le
    rw [facet_eq_of_mem hy] at m
    have e := lineMap_mem t⁻¹ (subset_affineSpan ℝ _ (mem_facet_self Φ x))
      (subset_affineSpan ℝ _ (ht m))
    rwa [lineMap_lineMap_right,inv_mul_cancel₀ ht0.ne',lineMap_apply_one] at e
  have le : affineSpan ℝ (facet Ψ x) ≤ affineSpan ℝ (facet Φ x) := affineSpan_le.mpr sub
  simpa only [direction_affineSpan] using AffineSubspace.direction_le le

end CuspidalInduction.CutSpace
