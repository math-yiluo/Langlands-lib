import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction

/-! # The common trace-density scale in the Harris stable orbital formula -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal BigOperators TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section Compatible

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableMul H] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μ : Measure G} {η : Measure H} [IsMulRightInvariant η]
  {ν : Measure (LeftQuotient H)}

private theorem isCompatible_scaleSubgroup (h : IsCompatible H μ η ν) (b : ℝ≥0) (hb : b ≠ 0) :
    IsCompatible H μ (b • η) (b⁻¹ • ν) := by
  have havg (f : G → ℂ) : quotientAverage H (b • η) f = b • quotientAverage H η f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, Pi.smul_apply, quotientAverage_mk, integral_smul_nnreal_measure]
  refine ⟨?_, ?_, fun g => (h.right_invariant g).smul_measure b⁻¹, ?_, ?_⟩
  · intro hn
    apply h.nonzero
    rw [← inv_smul_smul₀ (inv_ne_zero hb) ν, hn, smul_zero]
  · let : ν.Regular := h.regular
    infer_instance
  · intro f hf hs
    rw [havg]
    change Integrable (fun q => (b : ℝ) • quotientAverage H η f q) (b⁻¹ • ν)
    exact ((h.averaging_integrable f hf hs).smul (b : ℝ)).smul_measure_nnreal
  · intro f hf hs
    rw [havg, integral_smul_nnreal_measure]
    change (↑(b⁻¹ : ℝ≥0) : ℝ) • (∫ q, (b : ℝ) • quotientAverage H η f q ∂ν) = _
    rw [integral_smul (b : ℝ), smul_smul, NNReal.coe_inv,
      inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hb), one_smul, h.integral_formula f hf hs]

end Compatible

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {μ : Measure ↥(normOne D.rationalInvolution)} {γ : (D.rationalInvolution.Points ℝ)} {c c' : ℝ}

private def OrbitalMeasures.rescaleDensity (M : OrbitalMeasures D C μ γ c)
    (b : ℝ≥0) (hb : b ≠ 0) (hc' : (b : ℝ) * c = c') : OrbitalMeasures D C μ γ c' := by
  let : IsHaarMeasure M.centralizer := M.haar
  let : IsMulRightInvariant M.centralizer := M.rightInvariant
  exact {
    centralizer := b • M.centralizer
    haar := IsHaarMeasure.nnreal_smul M.centralizer hb
    rightInvariant := inferInstance
    normalizedDensity := hc' ▸ HasTraceDensity.nnreal_smul M.normalizedDensity b
    quotient := b⁻¹ • M.quotient
    compatible := isCompatible_scaleSubgroup M.compatible b hb }

private def CompactFormMeasure.rescaleDensity (M : CompactFormMeasure D C γ c)
    (b : ℝ≥0) (hb : b ≠ 0) (hc' : (b : ℝ) * c = c') : CompactFormMeasure D C γ c' := by
  let : IsHaarMeasure M.measure := M.haar
  letI : BorelSpace (compactCentralizer M.point) := ⟨rfl⟩
  exact {
    point := M.point
    spectrum := M.spectrum
    measure := b • M.measure
    haar := IsHaarMeasure.nnreal_smul M.measure hb
    normalizedDensity := hc' ▸ HasTraceDensity.nnreal_smul M.normalizedDensity b
    volume_pos := by
      change 0 < (b • M.measure).real Set.univ
      rw [measureReal_nnreal_smul_apply]
      exact mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)) M.volume_pos }

private def StableClassMeasures.rescaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) : StableClassMeasures D C μ γ where
  densityScale := (b : ℝ) * M.densityScale
  densityScale_pos := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)) M.densityScale_pos
  size := M.size
  representatives := M.representatives
  semisimple := M.semisimple
  inStableClass := M.inStableClass
  distinct := M.distinct
  exhaustive := M.exhaustive
  orbital i := (M.orbital i).rescaleDensity D C b hb rfl
  compactForm e := (M.compactForm e).rescaleDensity D C b hb rfl

private theorem stableOrbitalIntegral_rescaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) (f : G → ℂ) :
    stableOrbitalIntegral D C (M.rescaleDensity D C b hb) f =
      (((b⁻¹ : ℝ≥0) : ℝ) : ℂ) * stableOrbitalIntegral D C M f := by
  unfold stableOrbitalIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change centralizerSign D C (M.representatives i) * orbitalIntegral
      (normalized σ (M.representatives i)) (b⁻¹ • (M.orbital i).quotient)
      (orbitalTest D (M.representatives i) f) = _
  rw [DiscreteSeriesSelection.orbitalIntegral_nnreal_smul, mul_left_comm]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The stable orbital formula restricted to data of common trace-density
scale one. Both the actual real centralizers and the compact centralizer
use this same scale. -/
def HasStableOrbitalValuesAtUnitDensity (μ : Measure G₁) (f : G → ℂ) : Prop :=
  ∀ (γ : G), IsSemisimple D C γ → ∀ M : StableClassMeasures D C μ γ, M.densityScale = 1 →
    (∀ i, Integrable
      (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
        (orbitalTest D (M.representatives i) f)) (M.orbital i).quotient) ∧
    (¬ IsElliptic D C γ → stableOrbitalIntegral D C M f = 0) ∧
    ∀ e : IsElliptic D C γ, stableOrbitalIntegral D C M f =
      compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) /
        (((M.compactForm e).measure Set.univ).toReal : ℂ)

/-- The stable orbital formula at unit density implies the same formula at
every common positive density scale. -/
theorem hasStableOrbitalValues_of_unitDensity {f : G → ℂ}
    (hf : HasStableOrbitalValuesAtUnitDensity D C ρ μ f) : HasStableOrbitalValues D C ρ μ f := by
  intro γ hγ M
  let d := M.densityScale.toNNReal
  let b := d⁻¹
  have hd : (d : ℝ) = M.densityScale := Real.coe_toNNReal _ M.densityScale_pos.le
  have hd0 : d ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    rw [hd]
    exact M.densityScale_pos.ne'
  have hb : b ≠ 0 := inv_ne_zero hd0
  let N := M.rescaleDensity D C b hb
  have hscale : N.densityScale = 1 := by
    change (↑(d⁻¹ : ℝ≥0) : ℝ) * M.densityScale = 1
    rw [NNReal.coe_inv, hd, inv_mul_cancel₀ M.densityScale_pos.ne']
  obtain ⟨hints, hnon, hell⟩ := hf γ hγ N hscale
  let z : ℂ := Complex.ofReal (b : ℝ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hb)
  have hz' : (((b⁻¹ : ℝ≥0) : ℝ) : ℂ) = z⁻¹ := by
    change Complex.ofReal (↑(b⁻¹ : ℝ≥0)) = _
    rw [NNReal.coe_inv, Complex.ofReal_inv]
  have horbit : stableOrbitalIntegral D C N f = z⁻¹ * stableOrbitalIntegral D C M f := by
    rw [show N = M.rescaleDensity D C b hb from rfl, stableOrbitalIntegral_rescaleDensity, hz']
  refine ⟨fun i => ?_, fun he => ?_, fun e => ?_⟩
  · have h := hints i
    change Integrable (twistedOrbitFunction (MonoidHom.id G₁)
      (normalized σ (M.representatives i)) (orbitalTest D (M.representatives i) f))
      (b⁻¹ • (M.orbital i).quotient) at h
    simpa only [smul_smul, mul_inv_cancel₀ hb, one_smul] using h.smul_measure_nnreal (c := b)
  · have h := hnon he
    rw [horbit, mul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hz)
  · have hm : ((N.compactForm e).measure Set.univ).toReal =
        (b : ℝ) * ((M.compactForm e).measure Set.univ).toReal := by
      change (b • (M.compactForm e).measure).real Set.univ = _
      rw [measureReal_nnreal_smul_apply, measureReal_def]
    apply mul_left_cancel₀ (inv_ne_zero hz)
    rw [← horbit, hell e, hm, Complex.ofReal_mul]
    change _ / (z * _) = z⁻¹ * (_ / _)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl

/-- The stable orbital formula at unit density implies the full stable
orbital formula, for every ambient measure and function. -/
def HarrisKottwitzUnitDensityReductionStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  ∀ (ν : Measure G₁) (f : G → ℂ),
    HasStableOrbitalValuesAtUnitDensity D C ρ ν f → HasStableOrbitalValues D C ρ ν f

theorem harrisKottwitzUnitDensityReduction : HarrisKottwitzUnitDensityReductionStatement D C ρ :=
  fun _ _ hf => hasStableOrbitalValues_of_unitDensity D C ρ hf

end Langlands.Shimura.KottwitzReal
