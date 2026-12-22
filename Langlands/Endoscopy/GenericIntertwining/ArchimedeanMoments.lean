import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.BifiniteReproduction
import Langlands.Analysis.LocallyConvexWeakIntegral

/-! # Compact moments of a distribution on smooth vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis MeasureTheory
open Langlands.RealReductive.HilbertSmooth Langlands.RealReductive.CompactCompression

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (π : HilbertRepresentation.{v,b} G)

private def coordinateEquiv :
    HilbertSmooth R π ≃L[ℂ] (coordinates R π).range := by
  let e := LinearEquiv.ofInjective (coordinates R π) (coordinates_injective R π)
  refine ⟨e, (isEmbedding_coordinates R π).continuous.subtype_mk _,
    (isEmbedding_coordinates R π).isInducing.continuous_iff.mpr ?_⟩
  have h : (coordinates R π) ∘ e.symm = Subtype.val :=
    funext fun v => congrArg Subtype.val (e.apply_symm_apply v)
  change Continuous ((coordinates R π) ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

variable {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Measure K) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ]

omit [ρ.IsHaarMeasure] in
private theorem weak_average (a : C(K, ℂ)) (v : HilbertSmooth R π) :
    ∃ u, HasWeakIntegral ρ (fun k : K => a k • action R π k.val v) u := by
  let e := coordinateEquiv R π
  let : IsUniformAddGroup (coordinates R π).range :=
    (coordinates R π).range.toAddSubgroup.isUniformAddGroup
  let : LocallyConvexSpace ℝ (coordinates R π).range :=
    LocallyConvexSpace.induced ((coordinates R π).range.subtype.restrictScalars ℝ)
  let : CompleteSpace (coordinates R π).range :=
    completeSpace_coe_iff_isComplete.mpr (isClosedEmbedding_coordinates R π).isClosed_range.isComplete
  have hc : Continuous fun k : K => e (a k • action R π k.val v) :=
    e.continuous.comp (a.continuous.smul
      ((continuous_action R π).comp (continuous_subtype_val.prodMk continuous_const)))
  obtain ⟨u, hu⟩ := exists_hasWeakIntegral_of_continuous_hasCompactSupport
    (μ := ρ) hc (HasCompactSupport.of_compactSpace _)
  refine ⟨e.symm u, ?_⟩
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    using hu.map e.symm.toContinuousLinearMap

omit [ρ.IsHaarMeasure] in
private theorem underlying_average (a : C(K, ℂ)) (v u : HilbertSmooth R π)
    (h : HasWeakIntegral ρ (fun k : K => a k • action R π k.val v) u) :
    derivative R π [] u = average K ρ π a (derivative R π [] v) := by
  have hi : Integrable (fun k : K => a k • π.action k.val (derivative R π [] v)) ρ :=
    (a.continuous.smul (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [average_apply]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  rw [← ℓ.integral_comp_comm hi]
  simpa only [map_smul, derivative_nil_action] using (h.map (derivative R π [])).apply ℓ

/-- Every left-finite compact moment of a smooth distribution is represented by a
bounded functional on the original Hilbert space of an admissible representation. -/
theorem boundedMoment (hadm : Langlands.Archimedean.IsAdmissible π.action K)
    (a : C(K, ℂ)) (ha : IsLeftFinite a)
    (D : HilbertSmooth R π →L[ℂ] ℂ) :
    ∃ L : π.Space →L[ℂ] ℂ, ∀ v : HilbertSmooth R π,
      (∫ k : K, a k * D (action R π k.val v) ∂ρ) = L (derivative R π [] v) := by
  let T := average K ρ π a
  let : FiniteDimensional ℂ T.range := finite_average K ρ π hadm ha
  obtain ⟨d, hd⟩ := LinearMap.exists_extend (D.toLinearMap.comp (toSmooth R π).symm.toLinearMap)
  let E := (d.comp T.range.subtype).toContinuousLinearMap
  refine ⟨E.comp T.rangeRestrict, fun v => ?_⟩
  obtain ⟨u, hu⟩ := weak_average R π ρ a v
  have he : d (derivative R π [] u) = D u := LinearMap.congr_fun hd (toSmooth R π u)
  change _ = d (average K ρ π a (derivative R π [] v))
  rw [← underlying_average R π ρ a v u hu, he, hu.apply D]
  simp only [map_smul, smul_eq_mul]

/-- A choice of bounded functional representing a left-finite moment. -/
def compactMoment (hadm : Langlands.Archimedean.IsAdmissible π.action K)
    (a : C(K, ℂ)) (ha : IsLeftFinite a) (D : HilbertSmooth R π →L[ℂ] ℂ) :
    π.Space →L[ℂ] ℂ :=
  (boundedMoment R π ρ hadm a ha D).choose

theorem compactMoment_apply (hadm : Langlands.Archimedean.IsAdmissible π.action K)
    (a : C(K, ℂ)) (ha : IsLeftFinite a) (D : HilbertSmooth R π →L[ℂ] ℂ) (v : HilbertSmooth R π) :
    compactMoment R π ρ hadm a ha D (derivative R π [] v) =
      ∫ k : K, a k * D (action R π k.val v) ∂ρ :=
  ((boundedMoment R π ρ hadm a ha D).choose_spec v).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
