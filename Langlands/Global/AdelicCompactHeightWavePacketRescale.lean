import Langlands.Global.AdelicCompactHeightWavePacketGram
import Langlands.Analysis.HeightProfileFilter

/-! # Rescaling height coordinates in a compact wave packet -/

noncomputable section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

namespace Langlands.Analysis

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- Rescale a height test by precomposition with scalar multiplication. -/
def rescaleHeightProfile (a : ℝ) (f : V → ℂ) (x : V) := f (a • x)

theorem contDiff_rescaleHeightProfile (a : ℝ) {f : V → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaleHeightProfile a f) :=
  h.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : V => a • x) by fun_prop)

theorem hasCompactSupport_rescaleHeightProfile {a : ℝ} (ha : a ≠ 0) {f : V → ℂ}
    (h : HasCompactSupport f) : HasCompactSupport (rescaleHeightProfile a f) :=
  h.comp_homeomorph (Homeomorph.smulOfNeZero a ha)

theorem compactHeightLaplace_rescale (a : ℝ) (f : V → ℂ) (z : Fin n → ℂ) :
    compactHeightLaplace (rescaleHeightProfile a f) (fun j => (a : ℂ) * z j) =
      |(a ^ n)⁻¹| • compactHeightLaplace f z := by
  let g (x : V) := Complex.exp (-∑ j, z j * (x j : ℂ)) * f x
  have h := Measure.integral_comp_smul volume g a
  rw [show Module.finrank ℝ V = n by simp] at h
  refine Eq.trans ?_ h
  change (∫ x : V, Complex.exp (-∑ j, (a : ℂ) * z j * (x j : ℂ)) * f (a • x)) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [g, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_left_comm]

theorem heightProfileEval_rescale (a : ℝ) (ha : a ≠ 0) (f : smoothHeightProfiles) (z : ℂ) :
    compactHeightLaplace (rescaleHeightProfile a f.val) (fun _ => z) =
      |a⁻¹| • heightProfileEval ((a : ℂ)⁻¹ * z) f := by
  have h := compactHeightLaplace_rescale a f.val (fun _ => (a : ℂ)⁻¹ * z)
  simpa only [heightProfileEval_eq, pow_one, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha)]
    using h

end Langlands.Analysis

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Analysis

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem compactHeightSpectralCoefficient_rescale (a : ℝ) (f : V → ℂ) (σ t : Fin n → ℝ) :
    compactHeightSpectralCoefficient (rescaleHeightProfile a f) (a • σ) (a • t) =
      |(a ^ n)⁻¹| • compactHeightSpectralCoefficient f σ t := by
  unfold compactHeightSpectralCoefficient
  rw [← compactHeightLaplace_rescale]
  congr 1
  funext j
  simp [shiftedHeightParameter]
  ring

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G}
  {K : Subgroup (AdelicGroupPoints F G)}

/-- Simultaneous rescaling of the spectral chart, the shift and the height
profile preserves the compact wave packet pointwise. -/
theorem IsIwasawaCompact.compactHeightWavePacket_rescale (hK : IsIwasawaCompact p K)
    (φ : AdelicGroupPoints F G → ℂ) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    {a : ℝ} (ha : a ≠ 0) (σ : Fin n → ℝ) (f : V → ℂ) :
    hK.compactHeightWavePacket φ e (a • σ) (rescaleHeightProfile a f) =
      hK.compactHeightWavePacket φ (a • e) σ f := by
  funext g
  let k (t : Fin n → ℝ) := compactHeightSpectralCoefficient (rescaleHeightProfile a f) (a • σ) t *
    hK.eisensteinSeries φ (realToComplexParameter P (e (a • σ)) +
      imaginaryParameter F P (((2 * Real.pi) • e) t)) g
  have h := Measure.integral_comp_smul volume k a
  rw [show Module.finrank ℝ (Fin n → ℝ) = n by simp] at h
  apply smul_right_injective ℂ (show |(a ^ n)⁻¹| ≠ 0 by positivity)
  change |(a ^ n)⁻¹| • (∫ t, k t) = _
  dsimp only
  rw [← h, compactHeightWavePacket, shiftedEisensteinWavePacket, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [k, compactHeightSpectralCoefficient_rescale, smul_mul_assoc, LinearMap.smul_apply,
    map_smul]

end Langlands.Global.AdelicGroupPoints
