import Langlands.Covering.KazhdanPatterson.KPArchRadial
import Langlands.Covering.KazhdanPatterson.KPLinearSplitTrace
import Langlands.Global.ArchimedeanPlaceModel

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory NumberField
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "e" => archimedeanGLCoordinates K 2

/-- Read the matrix at one place in mixed coordinates. -/
def readPlace : A →* (M)ˣ :=
  match P with
  | .ofIsReal h => realPlaceGLProjection ⟨_, h⟩
  | .ofIsComplex h => complexPlaceGLProjection ⟨_, h⟩

omit [NumberField K] in
@[simp] theorem readPlace_inclusion (x : (M)ˣ) : readPlace P (P.mixedInclusion 2 x) = x := by
  cases P with
  | ofIsReal h => simp [readPlace, ArchimedeanPlaceModel.mixedInclusion,
      realPlaceGLProjection_realPlaceGL]
  | ofIsComplex h => simp [readPlace, ArchimedeanPlaceModel.mixedInclusion,
      complexPlaceGLProjection_complexPlaceGL]

theorem smooth_readPlace : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, M) ∞ (readPlace P) := by
  cases P with
  | ofIsReal h => exact contMDiff_realPlaceGLProjection ⟨_, h⟩
  | ofIsComplex h => exact contMDiff_complexPlaceGLProjection ⟨_, h⟩

/-- Keep just the normalized matrix at the chosen place. -/
def first (g : G) : G := (e).symm (P.mixedInclusion 2 (project (readPlace P (e g))))

/-- Split off the determinant-norm-one part at one place. -/
def factors : KPArchFactors K 2 where
  p := first P
  q g := (first P g)⁻¹ * g
  p_one := by simp [first]
  q_one := by simp [first]
  mul_eq g := mul_inv_cancel_left _ _
  smooth_p := by
    simp only [first, ContinuousMulEquiv.apply_symm_apply]
    exact P.contMDiff_mixedInclusion.comp (smooth_project.comp (smooth_readPlace P))
  smooth_q := by
    simp only [map_mul, map_inv, first, ContinuousMulEquiv.apply_symm_apply]
    exact (P.contMDiff_mixedInclusion.comp (smooth_project.comp (smooth_readPlace P))).inv.mul
      contMDiff_id

/-- Local logarithmic height with the normalized absolute value of the place. -/
def H (g : G) : ℝ := P.place.mult * height (readPlace P (e g))

/-- Embed the local maximal compact at one place. -/
def compact (x : U) : G := (e).symm (P.mixedInclusion 2 (Unitary.toUnits x))

/-- The diagonal translation for the normalized local height. -/
def diagonal (t : ℝ) : G := (e).symm (P.mixedInclusion 2 (shift (t / P.place.mult)))

theorem continuous_H : Continuous (H P) := continuous_const.mul (continuous_height.comp
  ((smooth_readPlace P).continuous.comp (e).continuous))

theorem continuous_compact : Continuous (compact P) := by
  have h : Continuous (Unitary.toUnits : U → (M)ˣ) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  exact (e).symm.continuous.comp (P.contMDiff_mixedInclusion.continuous.comp h)

theorem continuous_diagonal : Continuous (diagonal P) :=
  (e).symm.continuous.comp (P.contMDiff_mixedInclusion.continuous.comp
    (continuous_shift.comp (continuous_id.div_const _)))

omit [NumberField K] in
theorem H_diagonal (t : ℝ) (g : G) : H P (diagonal P t * g) = t + H P g := by
  have h : (P.place.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero
  simp [H, diagonal, height_shift, mul_add, mul_div_cancel₀ _ h]

omit [NumberField K] in
theorem H_compact (x : U) : H P (compact P x) = 0 := by
  simp [H, compact, height_unitary]

theorem H_first (x : U) (g : G) : H P (compact P x * g) = H P (compact P x * (factors P).p g) := by
  simp only [H, compact, factors, first, map_mul, ContinuousMulEquiv.apply_symm_apply,
    readPlace_inclusion]
  conv_lhs => rw [← height_project, map_mul]
  conv_rhs => rw [← height_project, map_mul, project_project]

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (ρ : Measure (Matrix.unitaryGroup (Fin 2) 𝕜)) [IsProbabilityMeasure ρ]

/-- Spectral mass for the normalized height at the chosen place. -/
def placeMass := kpArchSpectralMass μ (kpHeightSection (compact P) (H P)) (ρ.prod volume)

theorem placeMass_unbounded (ψ : KPArchBump K 2) (R : ℝ) (hR : 0 < R) :
    ∃ φ, R * ((factors P).bump φ ψ).mass μ ^ 2 < ‖placeMass P μ ρ ((factors P).bump φ ψ).val‖ :=
  KPArchFactors.heightMass_unbounded μ (factors P) ψ ρ (compact P) (H P) (diagonal P)
    (continuous_compact P) (continuous_H P) (continuous_diagonal P) (H_diagonal P)
    (H_compact P) (H_first P) R hR

end Langlands.KazhdanPatterson.KPArchRadial
