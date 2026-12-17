import Langlands.Representation.RealReductive.OrthogonalSumRestriction
import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration
import Mathlib.GroupTheory.Index

/-! # Length of a finite orthogonal sum under restriction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace
namespace Langlands.RealReductive.HilbertRepresentation
universe v w z l i k
variable {G : Type v} [Group G] [TopologicalSpace G] {π : HilbertRepresentation.{v,z} G}
  {H : Subgroup G} {σ : HilbertRepresentation.{v,w} H} {ρ : HilbertRepresentation.{v,l} G}

section Coordinates
variable {ι : Type i} [Fintype ι] {δ : ι → HilbertRepresentation.{v,w} G}
  (j : (a : ι) → (δ a).Space →ₗᵢ[ℂ] π.Space)
  (ho : ∀ a b, a ≠ b → ∀ x y, ⟪j a x,j b y⟫_ℂ = 0)
  (hs : Function.Surjective (fun y : (a : ι) → (δ a).Space => ∑ a, j a (y a)))

include ho hs in
theorem sum_adjoint_coordinates (x : π.Space) :
    ∑ a, j a ((j a).toContinuousLinearMap.adjoint x) = x := by
  obtain ⟨y,rfl⟩ := hs x
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (j a)
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, Finset.sum_eq_single a]
  · exact (j a).inner_map_map _ _
  · exact fun b _ hba => ho b a hba _ _
  · simp

include ho hs in
theorem sum_norm_sq_adjoint_coordinates (x : π.Space) :
    ∑ a, ‖(j a).toContinuousLinearMap.adjoint x‖ ^ 2 = ‖x‖ ^ 2 := by
  have he := congrArg (fun y => ⟪x,y⟫_ℂ) (sum_adjoint_coordinates j ho hs x)
  simp only [inner_sum] at he
  have h (a : ι) : ⟪x, j a ((j a).toContinuousLinearMap.adjoint x)⟫_ℂ =
      ⟪(j a).toContinuousLinearMap.adjoint x,(j a).toContinuousLinearMap.adjoint x⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (j a).toContinuousLinearMap _ x).symm
  simp_rw [h] at he
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← he, map_sum]
end Coordinates

variable [Fintype (G ⧸ H)]
  (j : σ.Space →ₗᵢ[ℂ] π.Space) (hj : ∀ (h : H) x, j (σ.action h x) = π.action h (j x))
  (hu : π.IsUnitary)

/-- Sum of the squared norms of the coordinates in the translates of a
subgroup summand, using one representative of each left coset. -/
def cosetProjectionNormSq (H : Subgroup G) [Fintype (G ⧸ H)]
    {σ : HilbertRepresentation.{v,w} H} (j : σ.Space →ₗᵢ[ℂ] π.Space) (x : π.Space) : ℝ :=
  ∑ q : G ⧸ H, ‖j.toContinuousLinearMap.adjoint (π.action q.out⁻¹ x)‖ ^ 2

omit [Fintype (G ⧸ H)] in
include hj hu in
private theorem projection_commute (g : G) (hg : g ∈ H) :
    Commute (j.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint) (π.action g) := by
  have hu' : (π.restrict H).IsUnitary := fun h => hu h
  have hσ := isUnitary_of_isometricEmbedding j hj hu'
  have hp := adjoint_mem_boundedIntertwiners σ.action (π.restrict H).action hσ hu'
    ⟨j.toContinuousLinearMap,hj⟩
  apply ContinuousLinearMap.ext
  intro x
  change j (j.toContinuousLinearMap.adjoint (π.action g x)) = π.action g _
  exact (congrArg j (hp ⟨g,hg⟩ x)).trans (hj ⟨g,hg⟩ _)

include hj hu in
private theorem cosetProjectionNormSq_eq (x : π.Space) :
    cosetProjectionNormSq H j x = (⟪x, finiteIndexConjugateSum π.action H
      (j.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint) (projection_commute j hj hu) x⟫_ℂ).re := by
  rw [cosetProjectionNormSq, finiteIndexConjugateSum, finsum_eq_sum_of_fintype,
    sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [quotientConjugate_out, mul_apply_eq_comp, mul_apply_eq_comp, ← hu q.out⁻¹,
    ← mul_apply_eq_comp (π.action q.out⁻¹) (π.action q.out), ← map_mul,
    inv_mul_cancel, map_one, one_apply_eq_self]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (j.toContinuousLinearMap.adjoint (π.action q.out⁻¹ x))).symm

include hj hu in
theorem norm_sq_adjoint_le_cosetProjectionNormSq (x : π.Space) :
    ‖j.toContinuousLinearMap.adjoint x‖ ^ 2 ≤ cosetProjectionNormSq H j x := by
  let q : G ⧸ H := QuotientGroup.mk 1
  have hq : q.out ∈ H := by
    have h1 : (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk q.out := (QuotientGroup.out_eq' q).symm
    simpa using QuotientGroup.eq.mp h1
  have hu' : (π.restrict H).IsUnitary := fun h => hu h
  have hσ := isUnitary_of_isometricEmbedding j hj hu'
  have hp := adjoint_mem_boundedIntertwiners σ.action (π.restrict H).action hσ hu'
    ⟨j.toContinuousLinearMap,hj⟩
  refine le_trans (b := ‖j.toContinuousLinearMap.adjoint (π.action q.out⁻¹ x)‖ ^ 2) ?_
    (Finset.single_le_sum (f := fun a : G ⧸ H =>
      ‖j.toContinuousLinearMap.adjoint (π.action a.out⁻¹ x)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q))
  let h : H := ⟨q.out⁻¹,H.inv_mem hq⟩
  have he : j.toContinuousLinearMap.adjoint (π.action q.out⁻¹ x) =
      σ.action h (j.toContinuousLinearMap.adjoint x) := hp h x
  rw [he]
  apply le_of_eq
  simpa only [inner_self_eq_norm_sq] using congrArg (fun z : ℂ => RCLike.re z)
    (hσ h (j.toContinuousLinearMap.adjoint x) (j.toContinuousLinearMap.adjoint x)).symm

include hj hu in
theorem exists_cosetProjectionNormSq_scalar (b : ρ.Space →ₗᵢ[ℂ] π.Space)
    (hb : ∀ g x, b (ρ.action g x) = π.action g (b x)) (hi : ρ.IsIrreducible) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y : ρ.Space, cosetProjectionNormSq H j (b y) = c * ‖y‖ ^ 2 := by
  let T : π.commutant := ⟨finiteIndexConjugateSum π.action H
    (j.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint) (projection_commute j hj hu), by
      refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
      rintro _ ⟨g,rfl⟩
      exact (finiteIndexConjugateSum_commute π.action H _ _ g).symm⟩
  have hb' := isUnitary_of_isometricEmbedding b hb hu
  have hT := summandEntry_mem_boundedIntertwiners b b hb hb hu hb' T
  obtain ⟨c,hc⟩ := exists_eq_scalar_of_unitary_commute ρ.action hb' hi (summandEntry b b T)
    (fun g => ContinuousLinearMap.ext (hT g))
  have he (y : ρ.Space) : cosetProjectionNormSq H j (b y) = c.re * ‖y‖ ^ 2 := by
    rw [cosetProjectionNormSq_eq j hj hu]
    change (⟪b.toContinuousLinearMap y,T.val (b y)⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change (⟪y,summandEntry b b T y⟫_ℂ).re = _
    rw [hc]
    change (⟪y,c • y⟫_ℂ).re = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, sq]
  refine ⟨c.re,?_,he⟩
  let := hi.1
  obtain ⟨y,hy⟩ := exists_ne (0 : ρ.Space)
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))
  rw [← he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

section Length
variable {ι : Type i} [Fintype ι] {κ : Type k} [Fintype κ]
  {δ : ι → HilbertRepresentation.{v,w} H} {τ : κ → HilbertRepresentation.{v,l} G}

/-- Counting multiplicities, the number of irreducible summands on a
finite-index subgroup is at most the full length times the index. -/
theorem IsOrthogonalSumOf.card_restrict_le_mul_index (hs : π.IsOrthogonalSumOf τ)
    (hu : π.IsUnitary) (hr : (π.restrict H).IsOrthogonalSumOf δ) :
    Fintype.card ι ≤ Fintype.card κ * H.index := by
  classical
  obtain ⟨a,ha,hoa,hsa⟩ := hr
  obtain ⟨b,hb,hob,hsb⟩ := hs
  let p (s : ι) := (a s).toContinuousLinearMap.adjoint
  let d (t : κ) := (b t).toContinuousLinearMap.adjoint
  choose c hc he using fun s t => exists_cosetProjectionNormSq_scalar (π := π) (σ := δ s)
    (ρ := τ t) (a s) (ha s).2 hu (b t) (hb t).2 (hb t).1
  have col (t : κ) : ∑ s, c s t = (H.index : ℝ) := by
    let := (hb t).1.1
    obtain ⟨x,hx⟩ := exists_ne (0 : (τ t).Space)
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    rw [Finset.sum_mul]
    simp_rw [← he, cosetProjectionNormSq]
    rw [Finset.sum_comm]
    have hq (q : G ⧸ H) : ∑ s, ‖p s (π.action q.out⁻¹ (b t x))‖ ^ 2 = ‖x‖ ^ 2 := by
      refine (sum_norm_sq_adjoint_coordinates (π := π.restrict H) a hoa hsa _).trans ?_
      change ‖π.action q.out⁻¹ (b t x)‖ ^ 2 = ‖x‖ ^ 2
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hu, inner_self_eq_norm_sq, (b t).norm_map]
    exact (Finset.sum_congr rfl fun q _ => hq q).trans (by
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
      _ = _ := by rw [Finset.sum_comm]; simp [col]
  exact_mod_cast h
end Length

end Langlands.RealReductive.HilbertRepresentation
