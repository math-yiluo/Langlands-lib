import Langlands.Representation.CuspidalInduction.SeparateTimes

/-! Along an affine ray count only zeros of moving cuts. At every
unmarked point the affine span is the original plane. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P}

def marks (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P) (d : V) : Set ℝ :=
  {t | ∃ f ∈ Ψ, f.linear d ≠ 0 ∧ f (t • d +ᵥ x) = 0}

variable {d : V} {t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem bounded_marks (d : V) (B : ℝ)
    (fin : ∀ b : Module.Dual ℝ V → ℝ, {f | f ∈ Ψ ∧ |f x| ≤ b f.linear}.Finite) :
    (marks Ψ x d ∩ Set.Icc 0 B).Finite := by
  refine ((fin (fun l => B * |l d|)).image (fun f => -f x / f.linear d)).subset ?_
  rintro t ⟨⟨f,hf,ne,e⟩,a,b⟩
  rw [AffineMap.map_vadd,map_smul,smul_eq_mul,vadd_eq_add] at e
  have r : f x = -(t*f.linear d) := by linarith
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · rw [r,abs_neg,abs_mul,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  change -f x / f.linear d = t
  rw [r,neg_neg,mul_div_cancel_right₀ _ ne]

omit [FiniteDimensional ℝ V] in
theorem initial_clear (hd : d ∈ vectorSpan ℝ (facet Ψ x)) : 0 ∉ marks Ψ x d := by
  rintro ⟨f,hf,ne,e⟩
  rw [zero_smul,zero_vadd] at e
  exact ne (span_wall f hf e hd)

omit [FiniteDimensional ℝ V] in
theorem same_plane (near : ∀ a, ∀ᶠ z in 𝓝 a, a ∈ facetClosure Ψ z)
    (hd : d ∈ vectorSpan ℝ (facet Ψ x)) (ht : t ∉ marks Ψ x d) :
    affineSpan ℝ (facet Ψ (t • d +ᵥ x)) = affineSpan ℝ (facet Ψ x) := by
  refine le_antisymm (plane_le (near _) ?_) (plane_le (near _) ?_)
  · intro f hf eq
    have h := LinearMap.mem_ker.mp (span_wall f hf eq hd)
    rw [AffineMap.map_vadd,map_smul,h,smul_zero,zero_vadd,eq]
  intro f hf eq
  have e : f.linear d = 0 := Classical.byContradiction fun ne => ht ⟨f,hf,ne,eq⟩
  rwa [AffineMap.map_vadd,map_smul,e,smul_zero,zero_vadd] at eq

open Set
omit [FiniteDimensional ℝ V] in
theorem incidence {a b : ℝ}
    (only : ∀ t ∈ marks Ψ x d, t ∈ uIcc a b → t = a) :
    a • d +ᵥ x ∈ facetClosure Ψ (b • d +ᵥ x) := by
  intro f hf
  let p := fun t : ℝ => t * f.linear d + f x
  have e (t : ℝ) : f (t • d +ᵥ x) = p t := by
    rw [AffineMap.map_vadd,map_smul,smul_eq_mul,vadd_eq_add]
  rw [e,e]
  by_cases h : p a = 0
  · exact .inl (sign_eq_zero_iff.mpr h)
  right
  have c : Continuous p := by unfold p; fun_prop
  have miss : 0 ∉ uIcc (p a) (p b) := by
    intro zero
    obtain ⟨t,ht,z⟩ := intermediate_value_uIcc c.continuousOn zero
    have ne : f.linear d ≠ 0 := by
      intro eq
      exact h ((show p a = p t by simp [p,eq]).trans z)
    exact h ((only t ⟨f,hf,ne,(e t).trans z⟩ ht) ▸ z)
  change ¬(min (p a) (p b) ≤ 0 ∧ 0 ≤ max (p a) (p b)) at miss
  rw [not_and_or,not_le,not_le] at miss
  rcases miss with hu|hu
  · rw [sign_pos (lt_of_lt_of_le hu (min_le_left _ _)),sign_pos (lt_of_lt_of_le hu (min_le_right _ _))]
  rw [sign_neg (lt_of_le_of_lt (le_max_left _ _) hu),sign_neg (lt_of_le_of_lt (le_max_right _ _) hu)]

end CuspidalInduction.CutSpace
