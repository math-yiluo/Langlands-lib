import Langlands.Representation.CuspidalInduction.MarkedRay

/-! At a marked time the moving cuts restrict to one hyperplane.
Its tangent plus the line of travel is exactly the original tangent. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P}

variable {d : V} {t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem along_plane (near : ∀ᶠ z in 𝓝 x, x ∈ facetClosure Ψ z)
    (hd : d ∈ vectorSpan ℝ (facet Ψ x)) (t : ℝ) :
    vectorSpan ℝ (facet Ψ (t • d +ᵥ x)) ≤ vectorSpan ℝ (facet Ψ x) := by
  rw [← direction_affineSpan,← direction_affineSpan]
  apply AffineSubspace.direction_le
  apply plane_le near
  intro f hf eq
  have e := LinearMap.mem_ker.mp (span_wall f hf eq hd)
  rw [AffineMap.map_vadd,map_smul,e,smul_zero,zero_vadd,eq]

omit [FiniteDimensional ℝ V] in
theorem wall_sum (near : ∀ a, ∀ᶠ z in 𝓝 a, a ∈ facetClosure Ψ z)
    (hd : d ∈ vectorSpan ℝ (facet Ψ x)) (sep : Separated Ψ x d)
    (ht : t ∈ marks Ψ x d) :
    vectorSpan ℝ (facet Ψ (t • d +ᵥ x)) ⊔ Submodule.span ℝ {d} =
      vectorSpan ℝ (facet Ψ x) := by
  obtain ⟨f,hf,ne,e⟩ := ht
  refine le_antisymm (sup_le (along_plane (near x) hd t)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))) ?_
  intro w hw
  let r := f.linear w / f.linear d
  have mem : w - r • d ∈ vectorSpan ℝ (facet Ψ (t • d +ᵥ x)) := by
    let y := t • d +ᵥ x
    have hy : (w - r • d) +ᵥ y ∈ affineSpan ℝ (facet Ψ y) := by
      apply in_plane (near y)
      intro g hg z
      have det : g.linear d * f x = f.linear d * g x := by
        unfold y at z
        rw [AffineMap.map_vadd,map_smul,smul_eq_mul,vadd_eq_add] at e z
        linear_combination g.linear d * e - f.linear d * z
      have a := sep f hf g hg det w hw
      have b : g.linear w = r * g.linear d := by
        unfold r
        rw [div_mul_eq_mul_div,eq_div_iff ne]
        exact (mul_comm _ _).trans (a.symm.trans (mul_comm _ _))
      rw [AffineMap.map_vadd,map_sub,map_smul,smul_eq_mul,b,sub_self,zero_vadd,z]
    have out := AffineSubspace.vsub_mem_direction hy
      (subset_affineSpan ℝ _ (mem_facet_self Ψ y))
    rw [direction_affineSpan,vadd_vsub] at out
    exact out
  exact Submodule.mem_sup.mpr ⟨_,mem,r • d,Submodule.mem_span_singleton.mpr
    ⟨r,rfl⟩,sub_add_cancel _ _⟩

theorem wall_rank (near : ∀ a, ∀ᶠ z in 𝓝 a, a ∈ facetClosure Ψ z)
    (hd : d ∈ vectorSpan ℝ (facet Ψ x)) (sep : Separated Ψ x d)
    (ht : t ∈ marks Ψ x d) :
    rank Ψ (t • d +ᵥ x) + 1 = rank Ψ x := by
  have sum := wall_sum near hd sep ht
  obtain ⟨f,hf,ne,e⟩ := ht
  have n : d ∉ vectorSpan ℝ (facet Ψ (t • d +ᵥ x)) :=
    fun h => ne (span_wall f hf e h)
  unfold rank
  rw [← sum,Submodule.finrank_sup_span_singleton n]

end CuspidalInduction.CutSpace
