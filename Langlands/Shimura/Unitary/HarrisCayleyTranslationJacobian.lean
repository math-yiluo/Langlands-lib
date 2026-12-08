import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The translation Jacobian in a Harris Cayley chart -/

noncomputable section

open Function NormedSpace Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "c" => harrisCayleyPoint n I d
local notation "C" => harrisCayleyCoord n I d
local notation "expG" => harrisUnitaryExp n I d

/-- In Euclidean Lie algebra coordinates, the Cayley frame is an endomorphism
of the coordinate space at each point. -/
def harrisCayleyCoordinateFrame (x : F) : F →L[ℝ] F :=
  (harrisCayleyFrameMap n I d x).comp (harrisLieCoord n I d).symm.toContinuousLinearMap

theorem continuous_harrisCayleyCoordinateFrame :
    Continuous (harrisCayleyCoordinateFrame (n := n) (I := I) (d := d)) := by
  have hparam : Continuous (harrisCayleyParam n I d) :=
    continuous_subtype_val.comp (harrisLieCoord n I d).symm.continuous
  have hmul : Continuous (fun x : F =>
      ContinuousLinearMap.mulLeftRight ℝ M (1 + harrisCayleyParam n I d x)
        (1 - harrisCayleyParam n I d x)) :=
    ((ContinuousLinearMap.mulLeftRight ℝ M).continuous.comp (continuous_const.add hparam)).clm_apply
      (continuous_const.sub hparam)
  let project : M →L[ℝ] F := (harrisLieCoord n I d : S →L[ℝ] F).comp (subspaceProj S)
  let includeFrame : F →L[ℝ] M := (S).subtypeL.comp (harrisLieCoord n I d).symm.toContinuousLinearMap
  have hhalf : Continuous (fun _ : F => (1 / 2 : ℝ)) := continuous_const
  have hproject : Continuous (fun _ : F => project) := continuous_const
  have hinclude : Continuous (fun _ : F => includeFrame) := continuous_const
  have h := hproject.clm_comp ((hhalf.smul hmul).clm_comp hinclude)
  exact h.congr fun x => by
    apply ContinuousLinearMap.ext
    intro w
    rfl

theorem harrisCayleyCoordinateFrame_det_ne_zero {x : F} (hx : x ∈ harrisCayleyDomain n I d) :
    (harrisCayleyCoordinateFrame x).det ≠ 0 := by
  intro hdet
  let L := (harrisCayleyCoordinateFrame x).toLinearMap
  have hr : LinearMap.range L < ⊤ := LinearMap.range_lt_top_of_det_eq_zero hdet
  obtain ⟨ξ, hξ, hξrange⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
  let ξ' : F →L[ℝ] ℝ := ξ.toContinuousLinearMap
  have hξ' : ξ' ≠ 0 := by
    intro heq
    exact hξ (congrArg ContinuousLinearMap.toLinearMap heq)
  have hb : Submodule.span ℝ (range (id : S → S)) = ⊤ := by simp
  obtain ⟨Y, hY⟩ := harrisCayleyFrame_span hb hx ξ' hξ'
  apply hY
  have hy : harrisCayleyFrame n I d Y x ∈ LinearMap.range L := by
    refine ⟨harrisLieCoord n I d Y, ?_⟩
    change (harrisCayleyFrameMap n I d x) ((harrisLieCoord n I d).symm (harrisLieCoord n I d Y)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hzero : ξ (harrisCayleyFrame n I d Y x) ∈ (⊥ : Submodule ℝ ℝ) := by
    rw [← hξrange]
    exact Submodule.mem_map_of_mem hy
  simpa [ξ'] using hzero

/-- The coordinate density of the left-invariant volume given by the
Euclidean volume form at the identity. -/
def harrisCayleyHaarDensity (x : F) : ℝ :=
  |(harrisCayleyCoordinateFrame x).det|⁻¹

theorem measurable_harrisCayleyHaarDensity :
    Measurable (harrisCayleyHaarDensity (n := n) (I := I) (d := d)) :=
  (ContinuousLinearMap.continuous_det.comp continuous_harrisCayleyCoordinateFrame).abs.measurable.inv

theorem continuousOn_harrisCayleyHaarDensity :
    ContinuousOn (harrisCayleyHaarDensity (n := n) (I := I) (d := d)) (harrisCayleyDomain n I d) :=
  (ContinuousLinearMap.continuous_det.comp continuous_harrisCayleyCoordinateFrame).abs.continuousOn.inv₀
    (fun _ hx => abs_ne_zero.mpr (harrisCayleyCoordinateFrame_det_ne_zero hx))

theorem harrisCayleyHaarDensity_pos {x : F} (hx : x ∈ harrisCayleyDomain n I d) :
    0 < harrisCayleyHaarDensity x :=
  inv_pos.mpr (abs_pos.mpr (harrisCayleyCoordinateFrame_det_ne_zero hx))

/-- The expression of left multiplication in Cayley coordinates. -/
def harrisCayleyLeftTransition (g : G) (x : F) : F := C (g * c x)

private theorem hasDerivAt_cayleyCoord_left_exp {y : F} (hy : y ∈ harrisCayleyDomain n I d)
    (Y : S) :
    HasDerivAt (fun t : ℝ => C (c y * expG (t • Y))) (harrisCayleyFrame n I d Y y) 0 := by
  have h := hasDerivAt_cayleyInverse_mul_exp
    (show IsUnit (1 - harrisCayleyParam n I d y) from hy) (Y : M)
  have h' := ((harrisLieCoord n I d : S →L[ℝ] F).comp
    (subspaceProj S)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [harrisCayleyFrame_apply]
  convert h' using 1
  · funext t
    change harrisLieCoord n I d (subspaceProj S (cayleyInverse
      (v (c y) * exp (t • (Y : M))))) = _
    rw [harrisUnitaryMatrix_harrisCayleyPoint hy]
    rfl
  · rfl

private theorem differentiableAt_cayleyLeftTransition (g : G) {x : F}
    (hx : x ∈ harrisCayleyDomain n I d) (hg : IsUnit (v (g * c x) + 1)) :
    DifferentiableAt ℝ (harrisCayleyLeftTransition g) x := by
  let f (z : F) := v g * cayleyTransform (harrisCayleyParam n I d z)
  have hf : AnalyticAt ℝ f x :=
    analyticAt_const.mul (analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint x hx)
  have heq : ∀ z ∈ harrisCayleyDomain n I d, f z = v (g * c z) := by
    intro z hz
    change v g * cayleyTransform (harrisCayleyParam n I d z) = v g * v (c z)
    rw [harrisUnitaryMatrix_harrisCayleyPoint hz]
  have hInv : AnalyticAt ℝ cayleyInverse (f x) :=
    analyticAt_cayleyInverse (by rwa [heq x hx])
  have hL : AnalyticAt ℝ (fun z : M => harrisLieCoord n I d (subspaceProj S z))
      (cayleyInverse (f x)) :=
    ((harrisLieCoord n I d : S →L[ℝ] F).comp (subspaceProj S)).analyticAt _
  refine (hL.comp (f := cayleyInverse ∘ f) (hInv.comp hf)).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_harrisCayleyDomain.mem_nhds hx] with z hz
  simp only [Function.comp_apply, heq z hz, harrisCayleyLeftTransition, harrisCayleyCoord]

/-- The absolute Jacobian of left multiplication changes the Cayley density
at the image point to the Cayley density at the source point. -/
def HarrisCayleyTranslationJacobianStatement : Prop :=
  ∀ (g : G) (x : F), x ∈ harrisCayleyDomain n I d → IsUnit (v (g * c x) + 1) →
    DifferentiableAt ℝ (harrisCayleyLeftTransition g) x ∧
      ENNReal.ofReal |(fderiv ℝ (harrisCayleyLeftTransition g) x).det| *
        ENNReal.ofReal (harrisCayleyHaarDensity (harrisCayleyLeftTransition g x)) =
      ENNReal.ofReal (harrisCayleyHaarDensity x)

theorem harrisCayleyTranslationJacobian :
    HarrisCayleyTranslationJacobianStatement (n := n) (I := I) (d := d) := by
  intro g x hx hg
  let T := harrisCayleyLeftTransition g
  let y := T x
  have hy : y ∈ harrisCayleyDomain n I d := harrisCayleyCoord_mem hg
  have hyG : c y = g * c x := harrisCayleyPoint_coord hg
  have hdiff := differentiableAt_cayleyLeftTransition g hx hg
  refine ⟨hdiff, ?_⟩
  have hcomp : (fderiv ℝ T x).comp (harrisCayleyCoordinateFrame x) =
      harrisCayleyCoordinateFrame y := by
    apply ContinuousLinearMap.ext
    intro w
    let Y := (harrisLieCoord n I d).symm w
    have hcurve : HasDerivAt (fun t : ℝ => C (g * (c x * expG (t • Y))))
        (harrisCayleyFrame n I d Y y) 0 := by
      simpa only [hyG, mul_assoc] using hasDerivAt_cayleyCoord_left_exp hy Y
    exact fderiv_comp_harrisCayleyPoint_frame (f := fun z => C (g * z)) hx Y hdiff hcurve
  have hdet : (fderiv ℝ T x).det * (harrisCayleyCoordinateFrame x).det =
      (harrisCayleyCoordinateFrame y).det := by
    change LinearMap.det (fderiv ℝ T x).toLinearMap *
      LinearMap.det (harrisCayleyCoordinateFrame x).toLinearMap = _
    rw [← LinearMap.det_comp]
    exact congrArg ContinuousLinearMap.det hcomp
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  change |(fderiv ℝ T x).det| * |(harrisCayleyCoordinateFrame y).det|⁻¹ =
    |(harrisCayleyCoordinateFrame x).det|⁻¹
  rw [← hdet, abs_mul, mul_inv]
  have hd : (fderiv ℝ T x).det ≠ 0 := by
    intro heq
    have hy' := harrisCayleyCoordinateFrame_det_ne_zero hy
    rw [← hdet, heq, zero_mul] at hy'
    exact hy' rfl
  rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hd), one_mul]

end Langlands.Shimura
