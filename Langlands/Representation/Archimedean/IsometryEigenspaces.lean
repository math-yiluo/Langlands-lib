import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Orthogonal eigenspaces of a linear isometry

For a family of subspaces on which a complex linear isometry acts by distinct
nonzero scalars, orthogonal projections detect the components of a vector.
If their sum is dense, any finite-dimensional invariant subspace lies in
the algebraic sum.
-/

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonal projection onto a subspace mapped onto itself by an isometry
commutes with that isometry. -/
theorem starProjection_commutes_of_map_eq (U : E →ₗᵢ[ℂ] E)
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (hS : S.map U.toLinearMap = S)
    (x : E) :
    S.starProjection (U x) = U (S.starProjection x) := by
  apply S.eq_starProjection_of_mem_orthogonal
  · have h := Submodule.mem_map_of_mem (f := U.toLinearMap) (S.starProjection_apply_mem x)
    rwa [hS] at h
  · rw [← map_sub U]
    have h := Submodule.mem_map_of_mem (f := U.toLinearMap) (S.sub_starProjection_mem_orthogonal x)
    rw [S.map_orthogonal U, hS] at h
    exact h.1

private theorem starProjection_eq_zero_iff (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (x : E) : S.starProjection x = 0 ↔ x ∈ Sᗮ := by
  change x ∈ S.starProjection.ker ↔ x ∈ Sᗮ
  rw [Submodule.ker_starProjection]

variable {ι : Type*} (D : ι → Submodule ℂ E) [∀ i, (D i).HasOrthogonalProjection]

theorem eq_zero_of_forall_starProjection_eq_zero
    (hDense : (⨆ i, D i).topologicalClosure = ⊤)
    {x : E} (hx : ∀ i, (D i).starProjection x = 0) : x = 0 := by
  have ho : x ∈ (⨆ i, D i)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    exact (Submodule.mem_iInf _).mpr fun i => (starProjection_eq_zero_iff (D i) x).mp (hx i)
  rw [← Submodule.orthogonal_closure, hDense, Submodule.top_orthogonal_eq_bot] at ho
  simpa only [Submodule.mem_bot] using ho

private theorem eq_sum_starProjection
    (hDense : (⨆ i, D i).topologicalClosure = ⊤)
    (hOrtho : Pairwise fun i j => (D i).IsOrtho (D j))
    (s : Finset ι) (x : E) (hx : ∀ i ∉ s, (D i).starProjection x = 0) :
    x = ∑ i ∈ s, (D i).starProjection x := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_starProjection_eq_zero D hDense
  intro i
  rw [map_sub, map_sum]
  have hzero (j : ι) (hji : j ≠ i) :
      (D i).starProjection ((D j).starProjection x) = 0 :=
    (starProjection_eq_zero_iff (D i) _).mpr
      (hOrtho hji ((D j).starProjection_apply_mem x))
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => hzero j hj),
      (D i).starProjection_eq_self_iff.mpr ((D i).starProjection_apply_mem x), sub_self]
  · rw [hx i hi, Finset.sum_eq_zero (fun j hj => hzero j (ne_of_mem_of_not_mem hj hi)), sub_self]

variable (U : E →ₗᵢ[ℂ] E) (μ : ι → ℂ)
  (hU : ∀ i x, x ∈ D i → U x = μ i • x) (hμ : ∀ i, μ i ≠ 0)

include hU hμ

theorem starProjection_isometry_apply (i : ι) (x : E) :
    (D i).starProjection (U x) = μ i • (D i).starProjection x := by
  have hm : (D i).map U.toLinearMap = D i := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      change U y ∈ D i
      rw [hU i y hy]
      exact (D i).smul_mem _ hy
    · intro y hy
      refine ⟨(μ i)⁻¹ • y, (D i).smul_mem _ hy, ?_⟩
      change U ((μ i)⁻¹ • y) = y
      rw [map_smul, hU i y hy, smul_smul, inv_mul_cancel₀ (hμ i), one_smul]
  rw [starProjection_commutes_of_map_eq U (D i) hm, hU i _ ((D i).starProjection_apply_mem x)]

private theorem starProjection_eq_zero_of_eigenvalue_ne (i : ι) {x : E} {ν : ℂ}
    (hx : U x = ν • x) (hne : μ i ≠ ν) : (D i).starProjection x = 0 := by
  have h := starProjection_isometry_apply D U μ hU hμ i x
  rw [hx, map_smul] at h
  have hzero : (μ i - ν) • (D i).starProjection x = 0 := by
    rw [sub_smul, ← h, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

theorem pairwise_isOrtho_of_isometry_eigenvalues (hDistinct : Function.Injective μ) :
    Pairwise fun i j => (D i).IsOrtho (D j) := by
  intro i j hij x hx
  exact (starProjection_eq_zero_iff (D j) x).mp
    (starProjection_eq_zero_of_eigenvalue_ne D U μ hU hμ j (hU i x hx) (hDistinct.ne hij.symm))

/-- A subspace in a dense sum of scalar subspaces with distinct eigenvalues
is the full eigenspace for its eigenvalue. -/
theorem mem_of_isometry_apply_eq_smul
    (hDense : (⨆ j, D j).topologicalClosure = ⊤) (hDistinct : Function.Injective μ)
    (i : ι) {x : E} (hx : U x = μ i • x) : x ∈ D i := by
  classical
  have he := eq_sum_starProjection D hDense
    (pairwise_isOrtho_of_isometry_eigenvalues D U μ hU hμ hDistinct) {i} x (by
      intro j hj
      exact starProjection_eq_zero_of_eigenvalue_ne D U μ hU hμ j hx
        (hDistinct.ne (by simpa only [Finset.mem_singleton] using hj)))
  rw [he, Finset.sum_singleton]
  exact (D i).starProjection_apply_mem x

/-- A finite-dimensional invariant subspace has components only in degrees
whose scalars occur as eigenvalues of the restricted operator. -/
theorem mem_iSup_of_finiteDimensional_isometry_invariant
    (hDense : (⨆ i, D i).topologicalClosure = ⊤) (hDistinct : Function.Injective μ)
    (S : Submodule ℂ E) [FiniteDimensional ℂ S] (hS : ∀ x ∈ S, U x ∈ S)
    {x : E} (hx : x ∈ S) : x ∈ ⨆ i, D i := by
  classical
  let V : Module.End ℂ S := U.toLinearMap.restrict (fun x hx => hS x hx)
  let t : Set ι := μ ⁻¹' {ν | V.HasEigenvalue ν}
  have ht : t.Finite := V.finite_hasEigenvalue.preimage hDistinct.injOn
  have hz (i : ι) (hi : i ∉ ht.toFinset) : (D i).starProjection x = 0 := by
    have he : V.eigenspace (μ i) = ⊥ := by
      by_contra hn
      exact hi (ht.mem_toFinset.mpr hn)
    have hs : Function.Surjective (V - μ i • (1 : Module.End ℂ S)) := LinearMap.surjective_of_injective
      (LinearMap.ker_eq_bot.mp (by simpa only [Module.End.eigenspace_def] using he))
    obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
    have hy' : U y.val - μ i • y.val = x := congrArg Subtype.val hy
    rw [← hy', map_sub, map_smul, starProjection_isometry_apply D U μ hU hμ, sub_self]
  rw [eq_sum_starProjection D hDense
    (pairwise_isOrtho_of_isometry_eigenvalues D U μ hU hμ hDistinct) ht.toFinset x hz]
  exact Submodule.sum_mem _ (fun i _ => (le_iSup D i) ((D i).starProjection_apply_mem x))

end Langlands.Archimedean
