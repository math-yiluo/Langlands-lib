import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Representation.Archimedean.RealBlockRotation
import Langlands.Representation.Archimedean.RealSwapLandingRankOne
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarCompactSmooth

/-! # The real rank-one Iwasawa factors in the angle coordinate -/

noncomputable section

open NumberField Set
open scoped Classical ContDiff Manifold Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

open Langlands.Archimedean
open Langlands.Archimedean.RealBlockRotation (blockRotation_apply)
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.GeneralLinear (transvectionUnit)
open Langlands.GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Langlands.Global
open Langlands.KazhdanPatterson (glCoordinateEmbedding contMDiff_glCoordinateEmbedding)

/-- The unsigned Weyl permutation of the two real coordinates. -/
def angleWeyl : Langlands.GeneralLinear 2 ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

/-- The signed rotation in the Iwasawa factorization of the real rank-one chart. -/
def angleCompact (θ : ℝ) : Langlands.GeneralLinear 2 ℝ :=
  Unitary.toUnits (signReflection 2 (0 : Fin 2)) * blockRotation 2 0 θ

theorem angleCompact_val (θ : ℝ) :
    (angleCompact θ).val = !![-Real.cos θ, Real.sin θ; Real.sin θ, Real.cos θ] := by
  have hr := blockRotation_apply (show 0 + 1 < 2 by decide) θ
  rw [angleCompact, Units.val_mul, Unitary.val_toUnits_apply, signReflection_val]
  ext i j
  rw [Matrix.diagonal_mul, hr]
  fin_cases i <;> fin_cases j <;> simp

theorem angleCompact_mem_unitaryCompact (θ : ℝ) : angleCompact θ ∈ unitaryCompact ℝ 2 :=
  (unitaryCompact ℝ 2).mul_mem (signReflection 2 (0 : Fin 2)).property
    (blockRotation_mem_unitaryCompact 2 0 θ)

theorem contMDiff_angleCompact :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞ angleCompact := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  apply ContDiff.contMDiff
  let e : (Fin 2 → Fin 2 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofLinearEquiv ℝ
  have h : ∀ i j, ContDiff ℝ ∞ (fun θ => (angleCompact θ).val i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [angleCompact_val] <;> fun_prop
  exact e.toLinearMap.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j)

/-- The diagonal at angle `θ` has entries `sin θ` and its inverse. -/
def angleDiagonal (θ : ℝ) (hθ : Real.sin θ ≠ 0) : Langlands.GeneralLinear 2 ℝ :=
  diagonalUnits ![Units.mk0 (Real.sin θ) hθ, (Units.mk0 (Real.sin θ) hθ)⁻¹]

local notation "h01" => (zero_ne_one : (0 : Fin 2) ≠ 1)

theorem angleWeyl_val : angleWeyl.val = !![0, 1; 1, 0] := rfl

/-- The real noncompact chart factors into its diagonal, upper transvection and
signed orthogonal rotation at the cotangent parameter. -/
theorem angleWeyl_mul_transvection_eq_iwasawa {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    angleWeyl * transvectionUnit 0 1 h01 (cotan θ) =
      angleDiagonal θ hθ * (transvectionUnit 0 1 h01 (cotan θ) * angleCompact θ) := by
  apply Units.ext
  simp only [Units.val_mul, angleWeyl_val, angleDiagonal,
    diagonalUnits_val, angleCompact_val, transvectionUnit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.add_apply, cotan, hθ]
  all_goals field_simp [hθ]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsReal w.property

/-- The signed real angle chart inserted at one infinite place and one coordinate pair. -/
def realPlaceAngleCompact (θ : ℝ) : ArchimedeanGL K r :=
  ArchimedeanPlaceModel.mixedInclusion P r (glCoordinateEmbedding e (angleCompact θ))

theorem contMDiff_realPlaceAngleCompact :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ (realPlaceAngleCompact w e) :=
  (ArchimedeanPlaceModel.contMDiff_mixedInclusion (n := r) P).comp
    ((contMDiff_glCoordinateEmbedding e).comp contMDiff_angleCompact)

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
