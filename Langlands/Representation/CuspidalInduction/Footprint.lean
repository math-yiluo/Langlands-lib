import Langlands.Representation.CuspidalInduction.WallRank

/-! Translate closed sign cells to the vector space based at the
point of crossing. Their vector spans are exactly the old tangents. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P}

def foot (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x y : P) : Set V :=
  {w | w +ᵥ x ∈ facetClosure Ψ y}

variable {y z : P}
omit [FiniteDimensional ℝ V] in
theorem foot_zero (h : x ∈ facetClosure Ψ y) : (0:V) ∈ foot Ψ x y := by
  change (0:V) +ᵥ x ∈ facetClosure Ψ y
  rwa [zero_vadd]

omit [FiniteDimensional ℝ V] in
theorem foot_top (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x y : P) : y -ᵥ x ∈ foot Ψ x y := by
  change (y -ᵥ x) +ᵥ x ∈ facetClosure Ψ y
  rw [vsub_vadd]
  exact mem_facetClosure_self _ _

omit [FiniteDimensional ℝ V] in
theorem foot_face (h : x ∈ facetClosure Ψ y) : foot Ψ x x ⊆ foot Ψ x y :=
  fun _ hw f hf => (hw f hf).imp_right (fun e => ((h f hf).elim
    (fun z => Or.inl (e.trans z)) (fun z => Or.inr (e.trans z)))) |>.elim Or.inl id

omit [FiniteDimensional ℝ V] in
theorem closed_plane (near : ∀ᶠ z in 𝓝 y, y ∈ facetClosure Ψ z)
    (h : x ∈ facetClosure Ψ y) : x ∈ affineSpan ℝ (facet Ψ y) := by
  apply in_plane near
  intro f hf e
  exact sign_eq_zero_iff.mp ((h f hf).elim id (fun r => r.trans (sign_eq_zero_iff.mpr e)))

omit [FiniteDimensional ℝ V] in
theorem foot_span (near : ∀ᶠ z in 𝓝 y, y ∈ facetClosure Ψ z)
    (h : x ∈ facetClosure Ψ y) :
    vectorSpan ℝ (foot Ψ x y) = vectorSpan ℝ (facet Ψ y) := by
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (foot_zero h),Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    have m := AffineSubspace.vsub_mem_direction
      (closed_plane near (show w +ᵥ x ∈ facetClosure Ψ y from hw)) (closed_plane near h)
    rw [direction_affineSpan,vadd_vsub] at m
    change w -ᵥ (0:V) ∈ vectorSpan ℝ (facet Ψ y)
    rwa [vsub_eq_sub,sub_zero]
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_facet_self Ψ y),Submodule.span_le]
  rintro _ ⟨p,hp,rfl⟩
  have a : p -ᵥ x ∈ foot Ψ x y := by
    change (p -ᵥ x) +ᵥ x ∈ facetClosure Ψ y
    rw [vsub_vadd]
    exact facet_subset_facetClosure_iff.mpr (mem_facetClosure_self _ _) hp
  have m := vsub_mem_vectorSpan ℝ a (foot_top Ψ x y)
  rwa [vsub_eq_sub,vsub_sub_vsub_cancel_right] at m

omit [FiniteDimensional ℝ V] in
theorem in_foot_span (near : ∀ᶠ z in 𝓝 y, y ∈ facetClosure Ψ z)
    (h : x ∈ facetClosure Ψ y) (hz : z ∈ affineSpan ℝ (facet Ψ y)) :
    z -ᵥ x ∈ affineSpan ℝ (foot Ψ x y) := by
  have mem := AffineSubspace.vsub_mem_direction hz (closed_plane near h)
  rw [direction_affineSpan,← foot_span near h,← direction_affineSpan] at mem
  have a := AffineSubspace.vadd_mem_of_mem_direction mem (subset_affineSpan ℝ _ (foot_zero h))
  rwa [vadd_eq_add,add_zero] at a

end CuspidalInduction.CutSpace
