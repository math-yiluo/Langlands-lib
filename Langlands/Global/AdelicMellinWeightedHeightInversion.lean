import Langlands.Analysis.CompactHeightLaplace
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicShiftedEisensteinWavePacket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Mellin inversion in adelic Iwasawa height coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ComplexInnerProductSpace

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Analysis

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "A" => AdelicGroupPoints F G

/-- Real Iwasawa height coordinates dual to the selected real spectral
directions. -/
def IsIwasawaCompact.mellinHeightCoordinates (hK : IsIwasawaCompact p K)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (g : A) : V :=
  WithLp.toLp 2 (fun j => realParameterPairing F P (e (Pi.single j 1)) (hK.height g))

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
private theorem realParameterPairing_eq_mellinHeightInner (hK : IsIwasawaCompact p K)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (t : Fin n → ℝ) (g : A) :
    realParameterPairing F P (e t) (hK.height g) =
      inner ℝ (WithLp.toLp 2 t : V) (hK.mellinHeightCoordinates e g) := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ((LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) (hK.height g)).comp
      (realParameterPairing F P)).comp e
  let B := Pi.basisFun ℝ (Fin n)
  have hL : L t = ∑ i, t i * L (Pi.single i 1) := by
    conv_lhs => rw [← B.sum_repr t]
    simp [B, map_sum, map_smul, smul_eq_mul]
  simpa [L, IsIwasawaCompact.mellinHeightCoordinates, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm] using hL

/-- The coefficient of a compact height profile on the real translate
through `σ`, in ordinary real function coordinates. -/
def compactHeightSpectralCoefficient (f : V → ℂ) (σ t : Fin n → ℝ) : ℂ :=
  compactHeightLaplace f (shiftedHeightParameter (WithLp.toLp 2 σ) (WithLp.toLp 2 t))

/-- Mellin weighting by the compact height coefficient recovers the
original section times the compact height test. The imaginary contour
parameter uses `2π` times the real Fourier coordinates. -/
theorem IsIwasawaCompact.mellinWeightedSection_compactHeight (hK : IsIwasawaCompact p K)
    (φ : A → ℂ) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (σ : Fin n → ℝ) {f : V → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hS : HasCompactSupport f) :
    Integrable (compactHeightSpectralCoefficient f σ) ∧
      ∀ g, hK.mellinWeightedSection φ (realToComplexParameter P (e σ))
        ((2 * Real.pi) • e) volume (compactHeightSpectralCoefficient f σ) g =
        φ g * f (hK.mellinHeightCoordinates e g) := by
  let c := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hc : MeasurePreserving c volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  obtain ⟨hb, hInv⟩ := compactHeightLaplace_inversion hf hS (c σ)
  refine ⟨hc.integrable_comp_of_integrable hb, fun g => ?_⟩
  let x := hK.mellinHeightCoordinates e g
  have hreal : hK.heightPower (realToComplexParameter P (e σ)) g =
      Complex.exp (inner ℝ (c σ) x : ℂ) := by
    rw [IsIwasawaCompact.heightPower, complexParameterPairing_realToComplex,
      realParameterPairing_eq_mellinHeightInner]
    rfl
  have himag (t : Fin n → ℝ) :
      hK.heightPower (imaginaryParameter F P (((2 * Real.pi) • e) t)) g =
        Complex.exp (((2 * Real.pi * inner ℝ (c t) x : ℝ) : ℂ) * Complex.I) := by
    rw [IsIwasawaCompact.heightPower, imaginaryParameter_eq_I_smul P, map_smul,
      LinearMap.smul_apply, smul_eq_mul, complexParameterPairing_realToComplex]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul,
      realParameterPairing_eq_mellinHeightInner]
    exact congrArg Complex.exp (mul_comm _ _)
  let q (t : V) := Complex.exp (((2 * Real.pi * inner ℝ t x : ℝ) : ℂ) * Complex.I) *
    compactHeightLaplace f (shiftedHeightParameter (c σ) t)
  have hInt : (∫ t, compactHeightSpectralCoefficient f σ t *
        hK.heightPower (imaginaryParameter F P (((2 * Real.pi) • e) t)) g) =
      ∫ t : V, q t := by
    rw [← hc.integral_comp c.measurableEmbedding q]
    apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    rw [himag]
    exact mul_comm _ _
  rw [IsIwasawaCompact.mellinWeightedSection, IsIwasawaCompact.parameterTwist, hreal, hInt,
    mul_assoc, show Complex.exp (inner ℝ (c σ) x : ℂ) * (∫ t : V, q t) = f x from hInv x]

end Langlands.Global.AdelicGroupPoints
