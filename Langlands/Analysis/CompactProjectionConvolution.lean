import Langlands.Analysis.CompactTranslationDerivative
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-! # Convolution on the right-translation invariant finite-dimensional subspaces of `C(K, ℂ)` -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace Langlands.Analysis

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
  (W : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ W]

local notation "J" => ContinuousMap.toLp (E := ℂ) 2 μ ℂ

private abbrev continuousMapL2Image : Submodule ℂ (Lp ℂ 2 μ) :=
  ((J).toLinearMap.comp W.subtype).range

private def continuousMapL2Equiv : W ≃ₗ[ℂ] continuousMapL2Image μ W :=
  LinearEquiv.ofInjective ((J).toLinearMap.comp W.subtype)
    ((ContinuousMap.toLp_injective μ).comp Subtype.val_injective)

local instance : FiniteDimensional ℂ (continuousMapL2Image μ W) :=
  Module.Finite.of_surjective (continuousMapL2Equiv μ W).toLinearMap
    (continuousMapL2Equiv μ W).surjective

/-- Orthogonal projection in `L²` onto the image of a finite-dimensional space
of continuous functions, returned as a continuous function in that space. -/
def compactL2Projection : C(K, ℂ) →L[ℂ] W :=
  (continuousMapL2Equiv μ W).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((continuousMapL2Image μ W).orthogonalProjectionOnto.comp J)

@[simp] theorem compactL2Projection_subtype (f : W) :
    compactL2Projection μ W f.val = f := by
  let e := continuousMapL2Equiv μ W
  change e.symm ((continuousMapL2Image μ W).orthogonalProjectionOnto (e f).val) = f
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, LinearEquiv.symm_apply_apply]

private theorem inner_compactL2Projection (w : W) (f : C(K, ℂ)) :
    ⟪J w.val, J (compactL2Projection μ W f).val⟫_ℂ = ⟪J w.val, J f⟫_ℂ := by
  let Y := continuousMapL2Image μ W
  let e := continuousMapL2Equiv μ W
  change ⟪(e w).val, (e (e.symm (Y.orthogonalProjectionOnto (J f)))).val⟫_ℂ =
    ⟪(e w).val, J f⟫_ℂ
  rw [LinearEquiv.apply_symm_apply]
  exact Y.inner_orthogonalProjectionOnto_eq_of_mem_left (e w) (J f)

variable [Group K] [IsTopologicalGroup K] [IsMulRightInvariant μ]

omit [IsOpenPosMeasure μ] in
private theorem inner_toLp_compactRightTranslate (u f : C(K, ℂ)) (k : K) :
    ⟪J u, J (compactRightTranslate k f)⟫_ℂ =
      ⟪J (compactRightTranslate k⁻¹ u), J f⟫_ℂ := by
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  simp only [compactRightTranslate_apply]
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using
    integral_mul_right_eq_self (μ := μ) (fun x => f x * (starRingEnd ℂ) (u (x * k⁻¹))) k

/-- The `L²` projection commutes with right translations whenever the
finite-dimensional subspace is right-translation invariant. -/
theorem compactL2Projection_rightTranslate
    (hW : ∀ (k : K) (f : W), compactRightTranslate k f.val ∈ W)
    (k : K) (f : C(K, ℂ)) :
    (compactL2Projection μ W (compactRightTranslate k f)).val =
      compactRightTranslate k (compactL2Projection μ W f).val := by
  apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
  let w : W := ⟨compactRightTranslate k (compactL2Projection μ W f).val,
    hW k (compactL2Projection μ W f)⟩
  let e := continuousMapL2Equiv μ W
  change (e (compactL2Projection μ W (compactRightTranslate k f))).val = (e w).val
  apply congrArg Subtype.val
  apply ext_inner_left ℂ
  intro y
  obtain ⟨u, rfl⟩ := e.surjective y
  change ⟪J u.val, J (compactL2Projection μ W (compactRightTranslate k f)).val⟫_ℂ =
    ⟪J u.val, J (compactRightTranslate k (compactL2Projection μ W f).val)⟫_ℂ
  rw [inner_compactL2Projection, inner_toLp_compactRightTranslate, inner_toLp_compactRightTranslate]
  exact (inner_compactL2Projection μ W ⟨_, hW k⁻¹ u⟩ f).symm

variable [IsInvInvariant μ]

/-- The projection onto a finite-dimensional right-translation invariant space
of continuous complex functions is left convolution by a continuous weight. -/
theorem exists_weight_eq_compactL2Projection
    (hW : ∀ (k : K) (f : W), compactRightTranslate k f.val ∈ W) :
    ∃ ψ : C(K, ℂ), ∀ (f : C(K, ℂ)) (k : K),
      (compactL2Projection μ W f).val k = ∫ x, ψ x * f (x⁻¹ * k) ∂μ := by
  let Y := continuousMapL2Image μ W
  let e := continuousMapL2Equiv μ W
  let q : Y →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ 1).comp
    (W.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let z : W := e.symm ((InnerProductSpace.toDual ℂ Y).symm q)
  have hq (f : C(K, ℂ)) :
      (compactL2Projection μ W f).val 1 = ∫ x, f x * (starRingEnd ℂ) (z.val x) ∂μ := by
    rw [← ContinuousMap.inner_toLp, ← inner_compactL2Projection]
    let y := Y.orthogonalProjectionOnto (J f)
    change q y = ⟪e (e.symm ((InnerProductSpace.toDual ℂ Y).symm q)), e (e.symm y)⟫_ℂ
    simp only [LinearEquiv.apply_symm_apply]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := y) (y := q)).symm
  let ψ : C(K, ℂ) :=
    ⟨fun x => (starRingEnd ℂ) (z.val x⁻¹), continuous_star.comp (z.val.continuous.comp continuous_inv)⟩
  refine ⟨ψ, fun f k => ?_⟩
  have h := congrArg (fun g : C(K, ℂ) => g 1) (compactL2Projection_rightTranslate μ W hW k f)
  simp only [compactRightTranslate_apply, one_mul] at h
  rw [← h, hq]
  simp only [compactRightTranslate_apply]
  rw [← integral_inv_eq_self (fun x => f (x * k) * (starRingEnd ℂ) (z.val x)) μ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change f (x⁻¹ * k) * (starRingEnd ℂ) (z.val x⁻¹) = ψ x * f (x⁻¹ * k)
    exact mul_comm _ _)

end Langlands.Analysis
