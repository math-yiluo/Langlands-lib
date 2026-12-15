import Langlands.Covering.KazhdanPatterson.KPArchPlaceTransfer
import Langlands.Covering.KazhdanPatterson.KPArchEllipticTransfer

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Pointwise Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
/-- Transfer one real matrix coordinate with the half-angle weight. -/
def realPlaceTransfer (f : G → ℂ) (g : G) : ℂ :=
  halfTransfer (fun x => f (putMatrix P x * away P g)) (getMatrix P g)

omit [NumberField K] in
theorem realPlaceTransfer_slice (f : G → ℂ) (x : (M)ˣ) (u : G) :
    realPlaceTransfer P f (putMatrix P x * away P u) =
      halfTransfer (fun y => f (putMatrix P y * away P u)) x := by simp [realPlaceTransfer]

theorem continuous_realPlaceTransfer {f : G → ℂ} (hf : Continuous f) :
    Continuous (realPlaceTransfer P f) := by
  have hl := continuous_lengthParam.comp (continuous_getMatrix P)
  have ht := continuous_realTrace.comp (continuous_getMatrix P)
  exact ((hl.add ht).sqrt.div (continuous_const.mul hl)
    (fun g => (mul_pos (by norm_num) (lengthParam_pos (getMatrix P g))).ne')).smul (hf.comp
      (((continuous_putMatrix P).comp ((continuous_radialRep _).comp (continuous_getMatrix P))).mul
      (continuous_away P)))

private theorem t2_r1 (B : Type*) [TopologicalSpace B] [T2Space B] : R1Space B := inferInstance

theorem hasCompactSupport_realPlaceTransfer {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (realPlaceTransfer P f) := by
  have : R1Space G := t2_r1 G
  apply HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_placeTransfer P (by decide : 0 < 2) hf).isCompact
  intro g hg
  apply subset_tsupport
  change placeTransfer P 2 f g ≠ 0
  rw [placeTransfer, radialTransfer, Nat.cast_ofNat]
  refine smul_ne_zero (inv_ne_zero (powerJac_pos (by decide : 0 < 2) _).ne') ?_
  intro h
  exact hg (by rw [realPlaceTransfer, halfTransfer]; exact smul_eq_zero_of_right _ h)

theorem biInvariant_slice {f : G → ℂ} (hf : BiInvariant P f) (u : G) (k l : U) (y : (M)ˣ) :
    f (putMatrix P (Unitary.toUnits k * y * Unitary.toUnits l) * away P u) =
      f (putMatrix P y * away P u) := by
  rw [map_mul, map_mul]
  change f (compact P k * putMatrix P y * compact P l * away P u) = _
  rw [mul_assoc, (away_compact P u l).symm.eq, ← mul_assoc, mul_assoc (compact P k) (putMatrix P y), hf.2]

open Real in
theorem realPlaceTransfer_elliptic (hI : RCLike.I = (0 : 𝕜)) {f : G → ℂ} (hf : BiInvariant P f)
    {s c : ℝ} (hs : s ^ 2 ≤ 4) {x y : ℝ → (M)ˣ} (hx : OnEllipse s c x)
    (hy : OnEllipse (s ^ 2 - 2) (2 * c) y) (u : G) :
    (∫ w in Ioi (√(4 - (s ^ 2 - 2) ^ 2)), realPlaceTransfer P f (putMatrix P (y w) * away P u)) =
      ∫ z in Ioi (√(4 - s ^ 2)), f (putMatrix P (x z) * away P u) := by
  simp only [realPlaceTransfer_slice]
  exact integral_elliptic_halfTransfer hI (f := fun v => f (putMatrix P v * away P u))
    (biInvariant_slice P hf u) hs hx hy

section Integral
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

theorem realPlaceTransfer_triangle (hI : RCLike.I = (0 : 𝕜))
    {f : G → ℂ} (hf : BiInvariant P f) (a b : 𝕜ˣ) (u : G) :
    (∫ z, realPlaceTransfer P f (putMatrix P (triangle (a ^ 2) (b ^ 2) z) * away P u) ∂ν) =
      ∫ z, f (putMatrix P (triangle a b z) * away P u) ∂ν := by
  simp only [realPlaceTransfer_slice]
  exact integral_triangle_halfTransfer ν hI (f := fun v => f (putMatrix P v * away P u))
    (biInvariant_slice P hf u) a b

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem real_triangle_same (a : 𝕜ˣ) (ha : (a : 𝕜) = (‖(a : 𝕜)‖ : 𝕜)) (x : 𝕜) :
    triangle a a x = shear x * dilate (Real.log ‖(a : 𝕜)‖) 1 := by
  apply Units.ext
  have hp := norm_pos_iff.mpr a.ne_zero
  rw [triangle_val, Units.val_mul, shear_val, ← sq, Real.sqrt_sq hp.le, ← ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilate, Real.exp_log hp, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two,
      RCLike.real_smul_eq_coe_mul, ← ha, mul_comm]

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)] (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

theorem signed_realPlaceTransfer_triangle (hI : RCLike.I = (0 : 𝕜))
    (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (a : 𝕜ˣ) (ha : (a : 𝕜) = (‖(a : 𝕜)‖ : 𝕜)) (u : G) :
    (∫ z, realPlaceTransfer P (signedKernel P μ s).val.val
      (putMatrix P (triangle (a ^ 2) (a ^ 2) z) * away P u) ∂ν) = 0 := by
  rw [realPlaceTransfer_triangle P ν hI (signedKernel_invariant P μ s)]
  let v := putMatrix P (dilate (Real.log ‖(a : 𝕜)‖) 1) * away P u
  have hq : q v = v := by
    change (putMatrix P (project (getMatrix P v)))⁻¹ * v = v
    rw [show v = putMatrix P _ * away P u from rfl, map_mul, get_putMatrix, get_away, mul_one,
      project_dilate, map_one, map_one, inv_one, one_mul]
  have h1 : compact P 1 = 1 := by simp [compact]
  have H := signedKernel_shear P μ ν s h v 1 1
  simp only [hq, h1, one_mul, mul_one] at H
  simp only [real_triangle_same a ha, map_mul, mul_assoc]
  exact H

end Integral
end Langlands.KazhdanPatterson.KPArchRadial
