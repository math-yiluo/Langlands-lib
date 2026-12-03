import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Dilation of Fourier distribution densities -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Module Set
open scoped NNReal

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
  [TopologicalSpace V] [ContinuousConstSMul F V]

/-- Pushforward of distributions by multiplication of the argument by a field unit. -/
def dilateDistribution (s : Fˣ) (D : Distribution V) : Distribution V :=
  D.comp (scalarDilation s⁻¹).toLinearMap

@[simp]
theorem dilateDistribution_apply (s : Fˣ) (D : Distribution V) (f : SchwartzBruhat V) :
    dilateDistribution s D f = D (scalarDilation s⁻¹ f) := rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]

/-- The Haar pushforward under scalar multiplication is given by the inverse
modulus of the scalar determinant. -/
theorem map_smul_addHaar (μ : AdditiveHaarMeasure V) (s : Fˣ) :
    μ.measure.map (Homeomorph.smul (α := V) s) =
      (distribHaarChar F s ^ finrank F V)⁻¹ • μ.measure := by
  let S : V ≃ₗ[F] V := LinearEquiv.smulOfNeZero F _ (s : F) (Units.ne_zero s)
  have hdet : LinearEquiv.det S = s ^ finrank F V := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change LinearMap.det ((s : F) • (LinearMap.id : V →ₗ[F] V)) =
      ((s ^ finrank F V : Fˣ) : F)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Units.val_pow_eq_pow_val]
  change μ.measure.map S = _
  rw [map_linearEquiv_addHaar, hdet, map_pow]

/-- Pulling a test back by inverse scalar dilation multiplies its Fourier transform
by the Haar modulus and dilates the transformed argument by the scalar. -/
theorem pairingFourierSB_scalarDilation (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (μ : AdditiveHaarMeasure V) (s : Fˣ) (f : SchwartzBruhat V) :
    pairingFourierSB ψ hs hn μ (scalarDilation s f) =
      (distribHaarChar F s ^ finrank F V : ℝ≥0) •
        scalarDilation s⁻¹ (pairingFourierSB ψ hs hn μ f) := by
  ext Y
  rw [pairingFourierSB_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, scalarDilation_apply,
    pairingFourierSB_apply, inv_inv]
  let e : V ≃ₜ V := Homeomorph.smul s
  let δ : ℝ≥0 := distribHaarChar F s ^ finrank F V
  have hδ : δ ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
  have hμ : μ.measure = δ • μ.measure.map e := by
    rw [map_smul_addHaar, smul_smul, mul_inv_cancel₀ hδ, one_smul]
  conv_lhs => rw [hμ]
  rw [integral_smul_nnreal_measure, e.measurableEmbedding.integral_map]
  congr 1
  apply integral_congr_ae
  filter_upwards with X
  change (ψ (B Y ((s : F) • X)) : ℂ) * scalarDilation s f (s • X) =
    (ψ (B ((s : F) • Y) X) : ℂ) * f X
  rw [scalarDilation_apply, inv_smul_smul, LinearMap.map_smul, LinearMap.map_smul₂]

/-- Dilation of the original distribution replaces a Fourier density `θ(Y)`
by `θ(s • Y)` for the same additive Haar measure. -/
def FourierDilationDensityStatement (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (μ : AdditiveHaarMeasure V) (s : Fˣ) (D : Distribution V) (θ : V → ℂ) : Prop :=
  (∀ f : SchwartzBruhat V,
    distributionFourier ψ hs hn μ D f = ∫ Y, θ Y * f Y ∂μ.measure) →
  ∀ f : SchwartzBruhat V, distributionFourier ψ hs hn μ (dilateDistribution s D) f =
    ∫ Y, θ (s • Y) * f Y ∂μ.measure

theorem fourierDilationDensity (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (μ : AdditiveHaarMeasure V) (s : Fˣ) (D : Distribution V) (θ : V → ℂ) :
    FourierDilationDensityStatement ψ hs hn μ s D θ := by
  intro h f
  let e : V ≃ₜ V := Homeomorph.smul s
  let δ : ℝ≥0 := distribHaarChar F s ^ finrank F V
  have hδ : δ ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
  have hChange :
      (∫ Y, θ (s • Y) * f Y ∂μ.measure) =
        δ⁻¹ • ∫ Y, θ Y * scalarDilation s f Y ∂μ.measure := by
    calc
      _ = ∫ Y, θ Y * scalarDilation s f Y ∂μ.measure.map e := by
        rw [e.measurableEmbedding.integral_map]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change θ (s • y) * f y = θ (s • y) * f (s⁻¹ • (s • y))
          rw [inv_smul_smul]
      _ = _ := by
        rw [show μ.measure.map e = δ⁻¹ • μ.measure from map_smul_addHaar μ s,
          integral_smul_nnreal_measure]
  rw [hChange, ← h (scalarDilation s f)]
  conv_rhs =>
    rw [distributionFourier_apply, pairingFourierSB_scalarDilation, LinearMap.map_smul_of_tower]
  rw [smul_smul]
  change _ = (δ⁻¹ * δ) • _
  rw [inv_mul_cancel₀ hδ, one_smul, distributionFourier_apply, dilateDistribution_apply]

/-- Local integrability is preserved by scalar dilation. -/
theorem locallyIntegrable_smulArgument (μ : AdditiveHaarMeasure V) (s : Fˣ)
    {θ : V → ℂ} (hθ : LocallyIntegrable θ μ.measure) :
    LocallyIntegrable (fun Y => θ (s • Y)) μ.measure := by
  have : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
  apply (locallyIntegrable_map_homeomorph (Homeomorph.smul s)).mp
  rw [map_smul_addHaar]
  apply locallyIntegrable_iff.mpr
  intro K hK
  rw [IntegrableOn, Measure.restrict_smul]
  exact (hθ.integrableOn_isCompact hK).smul_measure ENNReal.coe_ne_top

end Langlands.HarmonicAnalysis.UnitConjugation
