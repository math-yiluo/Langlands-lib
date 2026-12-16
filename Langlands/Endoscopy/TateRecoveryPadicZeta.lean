import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Additive form of the Tate integral and the p-adic zeta comparison -/

open MeasureTheory
open scoped ENNReal
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- A zero extension of the integrand at `s - 1` computes the Tate integral at `s`
against additive Haar measure, with the same integrability criterion. -/
theorem tateIntegral_to_additive {K : Type u} [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μ : AdditiveHaarMeasure K) (f : K → ℂ) (χ : Quasicharacter K) (s : ℂ)
    (g : K → ℂ) (hg₀ : g 0 = 0) (hg : ∀ x : Kˣ, g x = tateIntegrand f χ (s - 1) x) :
    (Integrable (tateIntegrand f χ s) (multiplicativeMeasure μ) ↔ Integrable g μ.measure) ∧
    (∫ x, tateIntegrand f χ s x ∂multiplicativeMeasure μ) = ∫ x, g x ∂μ.measure := by
  let d := fun x : Kˣ => ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue K x)⁻¹
  have hd : Measurable d :=
    ((Plancherel.continuous_residueNormalizedAbsoluteValue K).comp
      Units.continuous_val).measurable.inv.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ.measure.comap Units.val, d x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hshift : (fun x : Kˣ => (d x).toReal • tateIntegrand f χ s x) = g ∘ Units.val := by
    funext x
    have hpos := (LocalField.residueNormalizedAbsoluteValue K).pos x.ne_zero
    dsimp only [d, Function.comp_apply]
    rw [hg,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Complex.real_smul, Complex.ofReal_inv]
    unfold tateIntegrand absPower
    rw [sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_eq_mul_inv, mul_comm, mul_assoc]
  have he : MeasurableEmbedding (Units.val : Kˣ → K) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hz : ∀ x : K, x ∉ Set.range (Units.val : Kˣ → K) → g x = 0 := by
    intro x hx
    by_cases h : x = 0
    · exact h ▸ hg₀
    · exact (hx ⟨Units.mk0 x h, rfl⟩).elim
  unfold multiplicativeMeasure
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hd hfin, hshift,
      ← he.integrable_map_iff, he.map_comap]
    exact ⟨fun h => IntegrableOn.integrable_of_forall_notMem_eq_zero h hz, fun h => h.integrableOn⟩
  · rw [integral_withDensity_eq_integral_toReal_smul hd hfin, hshift,
      Function.comp_def, ← he.integral_map g, he.map_comap]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

/-- The p-adic additive-Haar formula uses the same normalized absolute value. -/
theorem padicZeta {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) :
    PadicZetaStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  let := borel F.Carrierˣ
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace F.Carrierˣ := ⟨rfl⟩
  intro μ f χ s
  apply tateIntegral_to_additive μ f χ s (LocalFactor.PadicAbelian.zetaIntegrand T f χ s)
  · simp [LocalFactor.PadicAbelian.zetaIntegrand]
  · intro x
    simp [LocalFactor.PadicAbelian.zetaIntegrand, LocalFactor.PadicAbelian.characterExtension,
      x.ne_zero, tateIntegrand, absPower, T.residueNormalizedAbsoluteValue_eq_normalizedAbs]

end Langlands.Endoscopy.TateRecovery
