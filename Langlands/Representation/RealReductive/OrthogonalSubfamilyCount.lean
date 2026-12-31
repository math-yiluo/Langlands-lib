import Langlands.Representation.RealReductive.OrthogonalSumIndexCount

/-! # Counting an orthogonal subfamily of a finite-index restriction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace
namespace Langlands.RealReductive.HilbertRepresentation
universe v w z l i k r
variable {G : Type v} [Group G] [TopologicalSpace G] {π : HilbertRepresentation.{v,z} G}
  {ι : Type i} {κ : Type k}

/-- A family of irreducibles with orthogonal equivariant isometric embeddings.
The family need not span the ambient representation. -/
def HasOrthogonalSubfamily (π : HilbertRepresentation.{v,z} G)
    (δ : ι → HilbertRepresentation.{v,w} G) : Prop :=
  ∃ j : (a : ι) → (δ a).Space →ₗᵢ[ℂ] π.Space,
    (∀ a, (δ a).IsIrreducible ∧ ∀ g x, j a ((δ a).action g x) = π.action g (j a x)) ∧
    ∀ a b, a ≠ b → ∀ x y, ⟪j a x,j b y⟫_ℂ = 0

section Coordinates
variable [Fintype ι] {δ : ι → HilbertRepresentation.{v,w} G}

theorem IsOrthogonalSumOf.hasOrthogonalSubfamily_of_embedding {ρ : HilbertRepresentation.{v,r} G}
    (hs : ρ.IsOrthogonalSumOf δ) (j : ρ.Space →ₗᵢ[ℂ] π.Space)
    (hj : ∀ g x, j (ρ.action g x) = π.action g (j x)) : π.HasOrthogonalSubfamily δ := by
  obtain ⟨b,hb,ho,_⟩ := hs
  exact ⟨fun a => j.comp (b a),fun a => ⟨(hb a).1,fun g x =>
    (congrArg j ((hb a).2 g x)).trans (hj g _)⟩,fun a c h x y =>
    (j.inner_map_map (b a x) (b c y)).trans (ho a c h x y)⟩

theorem sum_norm_sq_adjoint_coordinates_le
    (j : (a : ι) → (δ a).Space →ₗᵢ[ℂ] π.Space)
    (ho : ∀ a b, a ≠ b → ∀ x y, ⟪j a x,j b y⟫_ℂ = 0) (x : π.Space) :
    ∑ a, ‖(j a).toContinuousLinearMap.adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let y (a : ι) := (j a).toContinuousLinearMap.adjoint x
  let z := ∑ a, j a (y a)
  have hz (a : ι) : ⟪z,j a (y a)⟫_ℂ = ⟪y a,y a⟫_ℂ := by
    unfold z
    rw [sum_inner,Finset.sum_eq_single a]
    · exact (j a).inner_map_map _ _
    · exact fun b _ h => ho b a h _ _
    · simp
  have hx (a : ι) : ⟪x,j a (y a)⟫_ℂ = ⟪y a,y a⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (j a).toContinuousLinearMap _ x).symm
  have he : ⟪x,z⟫_ℂ = ⟪z,z⟫_ℂ := by
    exact (inner_sum _ _ _).trans ((Finset.sum_congr rfl fun a _ => (hx a).trans (hz a).symm).trans
      (inner_sum _ _ _).symm)
  have hnorm : ∑ a, ‖y a‖ ^ 2 = ‖z‖ ^ 2 := by
    simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [← he,← map_sum]
    exact congrArg _ ((Finset.sum_congr rfl fun a _ => (hx a).symm).trans (inner_sum _ _ _).symm)
  have hp := sq_nonneg ‖x - z‖
  rw [norm_sub_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq] at hp
  exact hnorm.trans_le (by linarith)
end Coordinates

variable {H : Subgroup G} [Fintype (G ⧸ H)] [Fintype ι] [Fintype κ]
  {δ : ι → HilbertRepresentation.{v,w} H} {τ : κ → HilbertRepresentation.{v,l} G}

/-- The index times the length bounds even a partial family of orthogonal
irreducible summands of the restriction, counting multiplicities. -/
theorem IsOrthogonalSumOf.card_subfamily_le_mul_index (hs : π.IsOrthogonalSumOf τ)
    (hu : π.IsUnitary) (hr : (π.restrict H).HasOrthogonalSubfamily δ) :
    Fintype.card ι ≤ Fintype.card κ * H.index := by
  classical
  obtain ⟨a,ha,hoa⟩ := hr
  obtain ⟨b,hb,hob,hsb⟩ := hs
  let p (s : ι) := (a s).toContinuousLinearMap.adjoint
  let d (t : κ) := (b t).toContinuousLinearMap.adjoint
  choose c hc he using fun s t => exists_cosetProjectionNormSq_scalar (π := π) (σ := δ s)
    (ρ := τ t) (a s) (ha s).2 hu (b t) (hb t).2 (hb t).1
  have col (t : κ) : ∑ s, c s t ≤ (H.index : ℝ) := by
    let := (hb t).1.1
    obtain ⟨x,hx⟩ := exists_ne (0 : (τ t).Space)
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    rw [Finset.sum_mul]
    simp_rw [← he, cosetProjectionNormSq]
    rw [Finset.sum_comm]
    have hq (q : G ⧸ H) : ∑ s, ‖p s (π.action q.out⁻¹ (b t x))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      refine (sum_norm_sq_adjoint_coordinates_le (π := π.restrict H) a hoa _).trans_eq ?_
      change ‖π.action q.out⁻¹ (b t x)‖ ^ 2 = ‖x‖ ^ 2
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hu, inner_self_eq_norm_sq, (b t).norm_map]
    exact (Finset.sum_le_sum fun q _ => hq q).trans_eq (by
      simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card])
  have row (s : ι) : 1 ≤ ∑ t, c s t := by
    let := (ha s).1.1
    obtain ⟨y,hy⟩ := exists_ne (0 : (δ s).Space)
    let x : π.Space := a s y
    have hx : ‖x‖ = ‖y‖ := (a s).norm_map y
    have hpx : p s x = y := DFunLike.congr_fun (a s).adjoint_comp_self y
    have hxy : ‖y‖ ≤ ∑ t, ‖p s (b t (d t x))‖ := by
      apply le_trans _ (norm_sum_le _ _)
      rw [← map_sum]
      have hsum : ∑ t, b t (d t x) = x := sum_adjoint_coordinates b hob hsb x
      rw [hsum, hpx]
    have hcs : (∑ t, ‖p s (b t (d t x))‖) ^ 2 ≤ (∑ t, c s t) * ∑ t, ‖d t x‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => hc s t)
        (fun t _ => sq_nonneg _) fun t _ => ?_
      rw [← he]
      exact norm_sq_adjoint_le_cosetProjectionNormSq (σ := δ s) (a s) (ha s).2 hu _
    have hnorm : ∑ t, ‖d t x‖ ^ 2 = ‖x‖ ^ 2 := sum_norm_sq_adjoint_coordinates b hob hsb x
    rw [hnorm,hx] at hcs
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))
    rw [one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hxy 2).trans hcs
  have h : (Fintype.card ι : ℝ) ≤ Fintype.card κ * (H.index : ℝ) := by
    calc
      _ = ∑ _s : ι, (1 : ℝ) := by simp
      _ ≤ ∑ s, ∑ t, c s t := Finset.sum_le_sum fun s _ => row s
      _ ≤ ∑ _t : κ, (H.index : ℝ) := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun t _ => col t
      _ = _ := by simp
  exact_mod_cast h

end Langlands.RealReductive.HilbertRepresentation
