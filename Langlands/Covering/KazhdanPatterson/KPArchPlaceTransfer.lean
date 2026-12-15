import Langlands.Covering.KazhdanPatterson.KPArchSignedKernel
import Langlands.Covering.KazhdanPatterson.KPArchRadialTransfer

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

/-- Insert a matrix at the selected place. -/
def putMatrix : (M)ˣ →* G := (e).symm.toMonoidHom.comp (P.mixedInclusion 2)

/-- Evaluate the infinite adelic matrix in the selected chart. -/
def getMatrix : G →* (M)ˣ := (readPlace P).comp (e).toMonoidHom

/-- Delete the full factor, including its central scale. -/
def away (u : G) : G := (putMatrix P (getMatrix P u))⁻¹ * u

theorem continuous_putMatrix : Continuous (putMatrix P) :=
  (e).symm.continuous.comp P.contMDiff_mixedInclusion.continuous

theorem continuous_getMatrix : Continuous (getMatrix P) :=
  (smooth_readPlace P).continuous.comp (e).continuous

theorem continuous_away : Continuous (away P) :=
  ((continuous_putMatrix P).comp (continuous_getMatrix P)).inv.mul continuous_id

section
omit [NumberField K]
@[simp] theorem get_putMatrix (x : (M)ˣ) : getMatrix P (putMatrix P x) = x := by
  change readPlace P ((e) ((e).symm (P.mixedInclusion 2 x))) = x
  simp

@[simp] theorem get_away (u : G) : getMatrix P (away P u) = 1 := by simp [away]

@[simp] theorem away_putMatrix_mul (x : (M)ˣ) (u : G) :
    away P (putMatrix P x * u) = away P u := by simp [away, mul_assoc]

@[simp] theorem away_away (u : G) : away P (away P u) = away P u := by
  rw [away, get_away, map_one, inv_one, one_mul]

theorem put_away (u : G) : putMatrix P (getMatrix P u) * away P u = u := mul_inv_cancel_left _ _

end
theorem q_of_get_eq_one {u : G} (hu : getMatrix P u = 1) : q u = u := by
  change (putMatrix P (project (getMatrix P u)))⁻¹ * u = u
  rw [hu, map_one, map_one, inv_one, one_mul]

theorem away_compact (u : G) (k : U) : Commute (away P u) (compact P k) := by
  simpa only [q_of_get_eq_one P (get_away P u), p_compact] using
    factors_commute P (away P u) (compact P k)

/-- Transfer the test in one variable while retaining the other infinite places. -/
def placeTransfer (n : ℕ) (f : G → ℂ) (g : G) : ℂ :=
  radialTransfer n (fun x => f (putMatrix P x * away P g)) (getMatrix P g)

omit [NumberField K] in
theorem placeTransfer_slice (n : ℕ) (f : G → ℂ) (x : (M)ˣ) (u : G) :
    placeTransfer P n f (putMatrix P x * away P u) =
      radialTransfer n (fun y => f (putMatrix P y * away P u)) x := by
  simp [placeTransfer]

theorem continuous_placeTransfer {n : ℕ} (hn : 0 < n) {f : G → ℂ} (hf : Continuous f) :
    Continuous (placeTransfer P n f) := by
  have h := continuous_distanceParam.comp (continuous_getMatrix P)
  exact (((continuous_powerJac n).comp (h.div_const (n : ℝ))).inv₀
    (fun _ => (powerJac_pos hn _).ne')).smul (hf.comp
      (((continuous_putMatrix P).comp ((continuous_radialRep _).comp (continuous_getMatrix P))).mul
      (continuous_away P)))

private theorem regularSpaceOfT2 (B : Type*) [TopologicalSpace B] [T2Space B] : R1Space B := inferInstance

theorem hasCompactSupport_placeTransfer {n : ℕ} (hn : 0 < n) {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (placeTransfer P n f) := by
  have hU : IsCompact (range (compact P)) := isCompact_range (continuous_compact P)
  have hS := (hf.isCompact.image (continuous_getMatrix P)).image
    ((continuous_putMatrix P).comp (continuous_radialRep n))
  have : R1Space G := regularSpaceOfT2 G
  apply HasCompactSupport.of_support_subset_isCompact
    (((hU.mul hS).mul hU).mul (hf.isCompact.image (continuous_away P)))
  intro g hg
  let x := getMatrix P g
  let y := radialRep (n : ℝ)⁻¹ x
  let v := putMatrix P y * away P g
  have hv : v ∈ tsupport f := by
    apply subset_tsupport
    intro h
    apply hg
    change (powerJac n (distanceParam x / n))⁻¹ • f v = 0
    rw [h, smul_zero]
  obtain ⟨k,l,he⟩ := radialRep_one x
  have hh : putMatrix P (radialRep n (getMatrix P v)) = putMatrix P (radialRep 1 x) := by
    rw [show v = putMatrix P y * away P g from rfl, map_mul, get_putMatrix, get_away, mul_one]
    unfold y
    rw [radialRep_mul _ (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨_, ⟨_, ⟨_, mem_range_self k, _, ⟨_, ⟨v, hv, rfl⟩, hh⟩, rfl⟩, _, mem_range_self l, rfl⟩,
    away P g, ⟨v, hv, by rw [show v = putMatrix P y * away P g from rfl, away_putMatrix_mul, away_away]⟩, ?_⟩
  change putMatrix P (Unitary.toUnits k) * putMatrix P (radialRep 1 x) *
    putMatrix P (Unitary.toUnits l) * away P g = g
  rw [← map_mul, ← map_mul, ← he]
  exact put_away P g

section Integral
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

theorem placeTransfer_triangle (hd : Module.finrank ℝ 𝕜 = 2) {n : ℕ} (hn : 0 < n)
    {f : G → ℂ} (hf : BiInvariant P f) (a b : 𝕜ˣ) (u : G) :
    (∫ z, placeTransfer P n f (putMatrix P (triangle (a ^ n) (b ^ n) z) * away P u) ∂ν) =
      ∫ z, f (putMatrix P (triangle a b z) * away P u) ∂ν := by
  simp only [placeTransfer_slice]
  refine integral_triangle_radialTransfer ν hd hn (f := fun y => f (putMatrix P y * away P u)) ?_ a b
  intro k l y
  rw [map_mul, map_mul]
  change f (compact P k * putMatrix P y * compact P l * away P u) = _
  rw [mul_assoc, (away_compact P u l).symm.eq, ← mul_assoc, mul_assoc (compact P k) (putMatrix P y), hf.2]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem triangle_same (a : 𝕜ˣ) (ha : (a : 𝕜) = (‖(a : 𝕜)‖ : 𝕜)) (x : 𝕜) :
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

theorem signed_transfer_triangle (hd : Module.finrank ℝ 𝕜 = 2) {n : ℕ} (hn : 0 < n)
    (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (a : 𝕜ˣ) (ha : (a : 𝕜) = (‖(a : 𝕜)‖ : 𝕜)) (u : G) :
    (∫ z, placeTransfer P n (signedKernel P μ s).val.val
      (putMatrix P (triangle (a ^ n) (a ^ n) z) * away P u) ∂ν) = 0 := by
  rw [placeTransfer_triangle P ν hd hn (signedKernel_invariant P μ s)]
  let v := putMatrix P (dilate (Real.log ‖(a : 𝕜)‖) 1) * away P u
  have hq : q v = v := by
    change (putMatrix P (project (getMatrix P v)))⁻¹ * v = v
    rw [show v = putMatrix P _ * away P u from rfl, map_mul, get_putMatrix, get_away, mul_one,
      project_dilate, map_one, map_one, inv_one, one_mul]
  have h1 : compact P 1 = 1 := by simp [compact]
  have H := signedKernel_shear P μ ν s h v 1 1
  simp only [hq, h1, one_mul, mul_one] at H
  simp only [triangle_same a ha, map_mul, mul_assoc]
  exact H

end Integral
end Langlands.KazhdanPatterson.KPArchRadial
