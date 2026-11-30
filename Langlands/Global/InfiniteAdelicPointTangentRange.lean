import Langlands.Global.InfiniteAdelicLeviWeightBasis
import Langlands.Global.InfiniteAdelicLeviEnveloping
import Langlands.GroupScheme.Lie.SubgroupLieBaseChange

/-! # Ranges of tangent maps of closed subgroups at infinity

The tangent map of a monomorphism is injective, as is its complexification. The real tangent
map of a closed subgroup has range the real span of the curve tangents of its image at infinity,
and its complexification has range the complex span of the scalar extensions of those tangents. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme Langlands.Algebra.ComplexLieExtension

variable (F : Type u) [Field F] [NumberField F]
  {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine G.X.left]
  {e d : ℕ} (hsmoothH : SmoothOfRelativeDimension e H.X.hom)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- The tangent map of a monomorphism is injective. -/
theorem pointTangent_injective (j : H ⟶ G) [Mono j.hom.hom] :
    Function.Injective (pointTangent F hsmoothH hsmooth j) := by
  intro X Y h
  apply tangentKernel_injective F hsmoothH
  apply Additive.ofMul.injective
  apply Lie.targetMapLinear_injective j (InfiniteAdeleRing F)
  rw [← tangentKernel_pointTangent, ← tangentKernel_pointTangent, h]

/-- The real span of the curve tangents of the image of a closed subgroup is the range of its
tangent map. -/
theorem mem_span_curveTangents_iff_mem_range (j : H ⟶ G)
    [IsClosedImmersion j.hom.hom.left]
    (X : letI := fun v : NumberField.InfinitePlace F =>
        InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    X ∈ Submodule.span ℝ (curveTangents F hsmooth
        (Set.range (H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))))) ↔
      X ∈ LinearMap.range (pointTangent F hsmoothH hsmooth j).toLinearMap := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  rw [mem_span_curveTangents_iff F hsmooth hsmoothH j X]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨Y, hY⟩ := tangentKernel_surjective F hsmoothH (Additive.toMul w)
    refine ⟨Y, ?_⟩
    apply tangentKernel_injective F hsmooth
    apply Additive.ofMul.injective
    change Additive.ofMul (tangentKernel F hsmooth (pointTangent F hsmoothH hsmooth j Y)) = _
    rw [tangentKernel_pointTangent, hY]
    exact hw
  · rintro ⟨Y, rfl⟩
    exact ⟨_, (tangentKernel_pointTangent F hsmoothH hsmooth j Y).symm⟩

/-- The range of the complexified tangent map of a closed subgroup is the complex span of the
curve tangents of its image. -/
theorem range_extendLieHom_pointTangent (j : H ⟶ G)
    [IsClosedImmersion j.hom.hom.left] :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hsmoothH
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F H hsmoothH
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    LinearMap.range (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j)).toLinearMap =
      Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) '' curveTangents F hsmooth
        (Set.range (H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))))) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  have h : LinearMap.range (pointTangentLieHom F hsmoothH hsmooth j).toLinearMap =
      Submodule.span ℝ (curveTangents F hsmooth
        (Set.range (H.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))))) := by
    ext X
    exact (mem_span_curveTangents_iff_mem_range F hsmoothH hsmooth j X).symm
  change LinearMap.range (LinearMap.baseChange ℂ
    (pointTangentLieHom F hsmoothH hsmooth j).toLinearMap) = _
  rw [Langlands.GroupScheme.Lie.range_baseChange ℂ, h, Submodule.baseChange_span]
  rfl

/-- The complexified tangent map of a monomorphism is injective. -/
theorem extendLieHom_pointTangent_injective (j : H ⟶ G) [Mono j.hom.hom] :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hsmoothH
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F H hsmoothH
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    Function.Injective (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (pointTangentLieHom F hsmoothH hsmooth j).toLinearMap (pointTangent_injective F hsmoothH hsmooth j)

end Langlands.Global.InfiniteAdelicGroupPoints
