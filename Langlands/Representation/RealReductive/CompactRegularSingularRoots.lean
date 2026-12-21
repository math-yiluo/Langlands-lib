import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.ConnectedCompactCartanReflection
import Langlands.Representation.RealReductive.CompactCartanCorootEvaluation
import Langlands.Representation.RealReductive.RealCartanInverseCayleyIteration

/-! # Singular roots of a parameter regular on compact roots -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam α β : t →ₗ[ℝ] ℂ}
set_option maxHeartbeats 900000

/-- The roots in the chosen chamber on which the parameter is singular. -/
def positiveSingularSystem (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)) :=
  {α ∈ Δ | R.rootPairing t lam α = 0}

namespace IsRegularOnCompactRoots
open private complexLieCartan_rootVector from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis

variable (hr : R.IsRegularOnCompactRoots lam) (ht : R.IsCompactCartan t)
include hr ht

private theorem neg_on_singular {Y : R.complexLieAlgebra} (ha : α ≠ 0)
    (hz : R.rootPairing t lam α = 0) (hy : Y ∈ R.rootSpace t α) :
    R.complexLieCartan Y = -Y := by
  by_cases h : Y = 0
  · simp [h]
  refine (complexLieCartan_rootVector R ht hy h).resolve_left fun he => ?_
  exact hr α ((R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht ha hy h).mpr
    (R.mem_kAlgebra_iff_complexLieCartan.mpr he)) hz

/-- Brackets of singular root spaces vanish unless their roots are opposite. -/
theorem lie_eq_zero {X Y : R.complexLieAlgebra} (ha : α ≠ 0) (hb : β ≠ 0)
    (hz : R.rootPairing t lam α = 0) (hw : R.rootPairing t lam β = 0)
    (hs : α + β ≠ 0) (hx : X ∈ R.rootSpace t α) (hy : Y ∈ R.rootSpace t β) :
    ⁅X,Y⁆ = 0 := by
  by_contra hn
  have hk : ⁅X,Y⁆ ∈ R.kAlgebra := by
    apply R.mem_kAlgebra_iff_complexLieCartan.mpr
    rw [R.complexLieCartan.map_lie, hr.neg_on_singular ht ha hz hx, hr.neg_on_singular ht hb hw hy, neg_lie,
      lie_neg, neg_neg]
  have hm : ⁅X,Y⁆ ∈ R.rootSpace t (α + β) := R.lie_mem_cartanRootSpace_add hx hy
  apply hr _ ((R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht hs hm hn).mpr hk)
  rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz hw ⊢
  rw [LinearMap.add_apply, Complex.add_im, hz, hw, zero_add]

/-- The two singular root spaces for `±α` centralize the root space for `β`,
so the coroot of `α` acts trivially there. -/
theorem orthogonal (ha : R.IsRoot t α) (hb : R.IsRoot t β)
    (hz : R.rootPairing t lam α = 0) (hw : R.rootPairing t lam β = 0)
    (hne : α ≠ β) (hop : α + β ≠ 0) : β (R.corootVector t α) = 0 := by
  obtain ⟨E,hE,F,hF,hef⟩ := R.exists_bracket_eq_corootVector ht ha
  obtain ⟨Y,hY,hY₀⟩ := (R.rootSpace t β).ne_bot_iff.mp hb.2
  have hn : R.rootPairing t lam (-α) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz ⊢
    rw [LinearMap.neg_apply, Complex.neg_im, hz, neg_zero]
  have hp : -α + β ≠ 0 := fun e => hne (by simpa using (neg_eq_iff_add_eq_zero.mpr e))
  have h := leibniz_lie E F Y
  rw [hr.lie_eq_zero ht ha.1 hb.1 hz hw hop hE hY,
    hr.lie_eq_zero ht (neg_ne_zero.mpr ha.1) hb.1 hn hw hp hF hY,
    lie_zero E, lie_zero F, add_zero, hef, (R.mem_rootSpace t).mp hY] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hY₀

omit hr ht in
private theorem pos_add_ne_zero (hΔ : R.IsPositiveSystem t Δ) (ha : α ∈ Δ) (hb : β ∈ Δ) :
    α + β ≠ 0 := by
  obtain ⟨X,_,rfl⟩ := hΔ
  have h : 0 < ((α + β) X).im := by
    rw [LinearMap.add_apply, Complex.add_im]
    exact add_pos ha.2 hb.2
  intro he
  simp [he] at h

theorem corootEvaluation_eq_zero (hΔ : R.IsPositiveSystem t Δ)
    (ha : α ∈ R.positiveSingularSystem lam Δ) (hb : β ∈ R.positiveSingularSystem lam Δ)
    (hne : α ≠ β) : R.compactCartanCorootEvaluation α β = 0 := by
  have he := hr.orthogonal ht (IsPositiveSystem.isRoot R t hΔ ha.1)
    (IsPositiveSystem.isRoot R t hΔ hb.1) ha.2 hb.2 hne (pos_add_ne_zero hΔ ha.1 hb.1)
  rw [compactCartanCorootEvaluation_apply, rootPairing, rootPairing, he, Complex.zero_im, mul_zero]

/-- Dominance forces both summands in any positive decomposition of a
singular root to be singular. Orthogonality rules out such a decomposition. -/
theorem simple (hΔ : R.IsPositiveSystem t Δ) (hd : R.IsDominant t Δ lam)
    (ha : α ∈ R.positiveSingularSystem lam Δ) : IsSimpleRoot Δ α := by
  refine ⟨ha.1,?_⟩
  intro x hx y hy he
  have hx' := IsPositiveSystem.isRoot R t hΔ hx
  have hy' := IsPositiveSystem.isRoot R t hΔ hy
  have hs : R.rootPairing t lam x + R.rootPairing t lam y = 0 := by
    have hz := ha.2
    rw [he] at hz
    simpa only [R.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.add_apply,
      Complex.add_im] using hz
  obtain ⟨hz,hw⟩ := (add_eq_zero_iff_of_nonneg (hd _ hx) (hd _ hy)).mp hs
  have h₁ := hr.corootEvaluation_eq_zero ht hΔ ha (β := x) ⟨hx,hz⟩
    (by rw [he]; exact fun h => hy'.1 (add_eq_left.mp h))
  have h₂ := hr.corootEvaluation_eq_zero ht hΔ ha (β := y) ⟨hy,hw⟩
    (by rw [he]; exact fun h => hx'.1 (add_eq_right.mp h))
  have h := R.compactCartanCorootEvaluation_self ht (IsPositiveSystem.isRoot R t hΔ ha.1)
  have hx₀ := congrArg (R.compactCartanCorootEvaluation α) he
  rw [h,map_add,h₁,h₂] at hx₀
  norm_num at hx₀

/-- Any two different positive singular roots are strongly orthogonal. -/
theorem stronglyOrthogonal (hΔ : R.IsPositiveSystem t Δ) (hd : R.IsDominant t Δ lam)
    (ha : α ∈ R.positiveSingularSystem lam Δ) (hb : β ∈ R.positiveSingularSystem lam Δ)
    (hne : α ≠ β) : R.AreStronglyOrthogonalCartanRoots t α β := by
  refine ⟨pos_add_ne_zero hΔ ha.1 hb.1, sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro h
    obtain ⟨X,hX,rfl⟩ := hΔ
    have hs : α + β ∈ R.positiveRootsOf t X := by
      refine ⟨h,?_⟩
      rw [LinearMap.add_apply, Complex.add_im]
      exact add_pos ha.1.2 hb.1.2
    have hz : R.rootPairing t lam (α + β) = 0 := by
      have h₁ := ha.2
      have h₂ := hb.2
      rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at h₁ h₂ ⊢
      rw [LinearMap.add_apply, Complex.add_im, h₁, h₂, zero_add]
    exact (hr.simple ht ⟨X,hX,rfl⟩ hd (α := α + β) ⟨hs,hz⟩).2 _ ha.1 _ hb.1 rfl
  · intro h
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ (α := α - β) h with hp | hp
    · exact (hr.simple ht hΔ hd ha).2 _ hp _ hb.1 (by abel)
    · exact (hr.simple ht hΔ hd hb).2 _ hp _ ha.1 (by abel)
end IsRegularOnCompactRoots
end Langlands.RealReductive.RealReductiveGroup
