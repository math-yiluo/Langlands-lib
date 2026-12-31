import Langlands.Representation.CuspidalInduction.Footprint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Cofinal sampling of the ray in an arbitrary direction. Marked
steps have the true orthogonal normal, even at oblique incidence.
Unmarked steps preserve the entire sign cell. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap Set
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x y z : P} {d : V}

structure Across (Ψ : Set (P →ᵃ[ℝ] ℝ)) (y z : P) (w : V) (x : P) : Prop where
  left : x ∈ facetClosure Ψ y
  right : x ∈ facetClosure Ψ z
  dim : rank Ψ x + 1 = rank Ψ y
  orth : ∀ a ∈ vectorSpan ℝ (facet Ψ x), ⟪w,a⟫ = 0
  back : ∃ a ∈ vectorSpan ℝ (facet Ψ x), ∃ t : ℝ, 0 < t ∧ y -ᵥ x = a + t • (-w)
  forth : ∃ a ∈ vectorSpan ℝ (facet Ψ x), ∃ t : ℝ, 0 < t ∧ z -ᵥ x = a + t • w

variable (near : ∀ a, ∀ᶠ z in 𝓝 a, a ∈ facetClosure Ψ z)
    (hd : d ∈ vectorSpan ℝ (facet Ψ x)) (sep : Separated Ψ x d)
include near hd sep in
theorem step_normal {a b : ℝ} (ab : a < b)
    (na : a ∉ marks Ψ x d) (nb : b ∉ marks Ψ x d)
    (one : (marks Ψ x d ∩ Icc a b).Subsingleton) :
    ∃ w ∈ vectorSpan ℝ (facet Ψ x),
      facetRel Ψ (a • d +ᵥ x) (b • d +ᵥ x) ∨
      ∃ p, Across Ψ (a • d +ᵥ x) (b • d +ᵥ x) w p := by
  by_cases hit : (marks Ψ x d ∩ Icc a b).Nonempty
  · obtain ⟨t,ht,at',tb⟩ := hit
    have at0 : a < t := at'.lt_of_ne (by intro e; exact na (e.symm ▸ ht))
    have tb0 : t < b := tb.lt_of_ne (by intro e; exact nb (e ▸ ht))
    let U := vectorSpan ℝ (facet Ψ (t • d +ᵥ x))
    let v := U.starProjection d
    have hv : v ∈ U := U.starProjection_apply_mem _
    have h0 := along_plane (near x) hd t
    refine ⟨d-v,Submodule.sub_mem _ hd (h0 hv),Or.inr ⟨t • d +ᵥ x,?_,?_,?_,?_,?_,?_⟩⟩
    · apply incidence
      intro r hr h
      rw [uIcc_comm,uIcc_of_le at'] at h
      exact one ⟨hr,h.1,h.2.trans tb⟩ ⟨ht,at',tb⟩
    · apply incidence
      intro r hr h
      rw [uIcc_of_le tb] at h
      exact one ⟨hr,at'.trans h.1,h.2⟩ ⟨ht,at',tb⟩
    · unfold rank
      rw [← direction_affineSpan ℝ (facet Ψ (a • d +ᵥ x)),same_plane near hd na,direction_affineSpan]
      exact wall_rank near hd sep ht
    · exact fun u hu => Submodule.starProjection_inner_eq_zero d u hu
    · refine ⟨_,U.smul_mem (a-t) hv,t-a,sub_pos.mpr at0,?_⟩
      rw [vadd_vsub_vadd_cancel_right,← sub_smul,smul_neg,← neg_smul,neg_sub,
        ← smul_add,add_sub_cancel]
    refine ⟨_,U.smul_mem (b-t) hv,b-t,sub_pos.mpr tb0,?_⟩
    rw [vadd_vsub_vadd_cancel_right,← sub_smul,← smul_add,add_sub_cancel]
  have inc : a • d +ᵥ x ∈ facetClosure Ψ (b • d +ᵥ x) := by
    apply incidence
    intro t ht h
    rw [uIcc_of_le ab.le] at h
    exact (hit ⟨t,ht,h⟩).elim
  refine ⟨d,hd,Or.inl (lower inc near ?_)⟩
  unfold rank
  rw [← direction_affineSpan,← direction_affineSpan,same_plane near hd na,same_plane near hd nb]

end CuspidalInduction.CutSpace
