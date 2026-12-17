import Langlands.Endoscopy.TateRecovery
import Langlands.Group.GL.LocalFieldTopology
import Langlands.LocalFactor.Abelian.Gamma
import Langlands.LocalFactor.Abelian.GaussEpsilon
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.RankinSelberg.PairFactorCharacterChangeMeasures

/-! # Simultaneous changes of character and measure in the Tate factors -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.TateRecovery

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

local notation "Haar" => @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)
local notation "Additive" => @UnitaryAdditiveCharacter F.Carrier _ T.topology
local notation "Character" => @Quasicharacter F.Carrier _ T.topology

/-- The additive measure for the character `x ↦ ψ(a x)`, given a self-dual measure for `ψ`. -/
def scaledHaar (μ : Haar) (a : F.Carrierˣ) : Haar :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  μ.scale (NNReal.sqrt (T.normalizedAbsUnits a : NNReal))
    (NNReal.sqrt_pos.mpr (Units.ne_zero _).bot_lt)

theorem scaledHaar_measure (μ : Haar) (a : F.Carrierˣ) :
    letI := T.topology
    letI := borel F.Carrier
    (scaledHaar T μ a).measure = NNReal.sqrt (T.normalizedAbsUnits a : NNReal) • μ.measure :=
  rfl

theorem scaledHaar_isSelfDual (ψ : Additive) (μ : Haar) (a : F.Carrierˣ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ μ → IsSelfDual (ψ.scale a) (scaledHaar T μ a) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro hμ
  apply IsSelfDual.scale_of_map hμ
  rw [padicScalarHaarScaling F T μ.measure a, NNReal.sq_sqrt]

private theorem sqrt_mul_exp (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (Real.sqrt x : ℂ) * Complex.exp ((s - 1) * (Real.log x : ℂ)) =
      Complex.exp ((s - 1 / 2) * (Real.log x : ℂ)) := by
  have h : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [← Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]
  rw [h, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The fixed-measure exponent `s - 1` becomes `s - 1/2` after the Haar change. -/
theorem epsilon_scale (χ : Character) (ψ : Additive) (μ : Haar) (a : F.Carrierˣ) (s : ℂ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel F.Carrier
    epsilon T χ (ψ.scale a) (scaledHaar T μ a).measure s =
      (χ a : ℂ) * absPower a (s - 1 / 2) * epsilon T χ ψ μ.measure s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  let c := NNReal.sqrt (T.normalizedAbsUnits a : NNReal)
  have hχ : ConductorAt T χ (T.multiplicativeConductor χ) := (conductorAt_iff T χ _).mpr rfl
  have hψ : (ψ.scale a).toAddChar = ψ.toAddChar.mulShift (a : F.Carrier) := rfl
  have hμ : (scaledHaar T μ a).measure = (c : ENNReal) • μ.measure := rfl
  have hc : (c : ℂ) = (Real.sqrt (T.normalizedAbs (a : F.Carrier)) : ℂ) := by
    rw [show (c : ℝ) = Real.sqrt (T.normalizedAbs (a : F.Carrier)) from Real.coe_sqrt]
  rw [epsilon, epsilon, hμ, epsilonAt_smul_measure, T.additiveConductor_scale, hψ,
    epsilonAt_mulShift T _ (uniformizerUnit_ord T) _ _ _ hχ,
    absPower, T.residueNormalizedAbsoluteValue_eq_normalizedAbs, hc,
    ← sqrt_mul_exp _ (T.normalizedAbs_pos a.ne_zero)]
  ring

/-- Scaling on the common regular domain, with no restriction on ramification. -/
theorem gammaValue_scale (χ : Character) (ψ : Additive) (μ : Haar) (a : F.Carrierˣ)
    (s : GammaRegularPoint T χ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    gammaValue T χ (ψ.scale a) (scaledHaar T μ a) s =
      (χ a : ℂ) * absPower a (s.val - 1 / 2) * gammaValue T χ ψ μ s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  rw [gammaValue, gammaValue, epsilon_scale, mul_assoc]

theorem absPower_uniformizer (s : ℂ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    absPower (uniformizerUnit T) s = spectralVariable T s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  rw [absPower, T.residueNormalizedAbsoluteValue_eq_normalizedAbs, uniformizerUnit_coe,
    T.normalizedAbs_uniformizer, Real.log_zpow, spectralVariable]
  congr 1
  push_cast
  ring

end Langlands.Endoscopy.TateRecovery
