import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Equivariant adjoint factorization through a Hilbert space -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open Function
open scoped InnerProductSpace

variable {V H₁ H₂ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  (t : V →ₗ[ℂ] H₁) (q : V →ₗ[ℂ] H₂)

/-- Factor a linear map through the range of another linear map. -/
def linearFactorOnRange (hker : t.ker ≤ q.ker) : t.range →ₗ[ℂ] H₂ :=
  ((LinearMap.ker t).liftQ q hker).comp t.quotKerEquivRange.symm.toLinearMap

theorem linearFactorOnRange_apply (hker : t.ker ≤ q.ker) (v : V) :
    linearFactorOnRange t q hker (t.rangeRestrict v) = q v := by
  have he : t.quotKerEquivRange ((LinearMap.ker t).mkQ v) = t.rangeRestrict v := Subtype.ext rfl
  rw [← he]
  change (LinearMap.ker t).liftQ q hker
    (t.quotKerEquivRange.symm (t.quotKerEquivRange ((LinearMap.ker t).mkQ v))) = q v
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- When `q` is bounded in the norm induced by `t`, its adjoint factor pairs
against `t v` by pairing against `q v` in the target. Equivariant Hilbert
isometries preserve this factor. -/
theorem exists_equivariant_adjoint_factor [CompleteSpace H₁] [CompleteSpace H₂]
    {K : Type*} (a : K → V ≃ₗ[ℂ] V) (b₁ : K → H₁ ≃ₗᵢ[ℂ] H₁) (b₂ : K → H₂ ≃ₗᵢ[ℂ] H₂)
    (ht : ∀ k v, t (a k v) = b₁ k (t v)) (hq : ∀ k v, q (a k v) = b₂ k (q v))
    (C : ℝ) (hbound : ∀ v, ‖q v‖ ≤ C * ‖t v‖) :
    ∃ B : H₂ →L[ℂ] H₁, (∀ v x, ⟪t v, B x⟫_ℂ = ⟪q v, x⟫_ℂ) ∧
      ∀ k x, B (b₂ k x) = b₁ k (B x) := by
  let M := t.range.topologicalClosure
  let i : t.range →ₗ[ℂ] M := t.range.inclusion t.range.le_topologicalClosure
  have hi : DenseRange i := by
    intro z
    rw [closure_subtype, ← Set.range_comp]
    change (z : H₁) ∈ closure (Set.range (Subtype.val : t.range → H₁))
    refine closure_mono ?_ z.property
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : t.ker ≤ q.ker := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    exact norm_le_zero_iff.mp (by simpa only [hv, norm_zero, mul_zero] using hbound v)
  let F := linearFactorOnRange t q hker
  have hF (y : t.range) : ‖F y‖ ≤ C * ‖i y‖ := by
    obtain ⟨v, hv⟩ := y.property
    rw [← show t.rangeRestrict v = y from Subtype.ext hv]
    change ‖F (t.rangeRestrict v)‖ ≤ C * ‖t v‖
    simpa only [F, linearFactorOnRange_apply] using hbound v
  let A : M →L[ℂ] H₂ := F.extendOfNorm i
  have hA (v : V) : A (i (t.rangeRestrict v)) = q v :=
    (LinearMap.extendOfNorm_eq hi ⟨C, hF⟩ _).trans (linearFactorOnRange_apply t q hker v)
  let B : H₂ →L[ℂ] H₁ := M.subtypeL.comp A.adjoint
  have hB (v : V) (x : H₂) : ⟪t v, B x⟫_ℂ = ⟪q v, x⟫_ℂ := by
    change ⟪i (t.rangeRestrict v), A.adjoint x⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hA]
  refine ⟨B, hB, fun k x => ?_⟩
  have hinv : Set.MapsTo (b₁ k) (Set.range t) (Set.range t) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨a k v, ht k v⟩
  let z : M := ⟨b₁ k (B x), hinv.closure (b₁ k).continuous (A.adjoint x).property⟩
  have hd : DenseRange (fun v => i (t.rangeRestrict v)) := by
    intro y
    refine closure_mono ?_ (hi y)
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := x.property
    exact ⟨v, congrArg i (Subtype.ext hv)⟩
  suffices A.adjoint (b₂ k x) = z from congrArg Subtype.val this
  apply hd.eq_of_inner_right ℂ
  intro v
  obtain ⟨w, rfl⟩ := (a k).surjective v
  change ⟪t (a k w), B (b₂ k x)⟫_ℂ = ⟪t (a k w), b₁ k (B x)⟫_ℂ
  rw [hB, ht, hq, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, hB]

end Langlands.Analysis
