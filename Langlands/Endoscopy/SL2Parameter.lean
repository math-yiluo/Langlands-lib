import Langlands.Endoscopy.SL2Normalization
import Langlands.LocalFactor.Abelian.NormalizedTwist
import Langlands.LocalFactor.Abelian.GaussEpsilon
import Langlands.LocalField.PadicResidueNormalization

/-! # The root parameter and the shifted normalizing factor of SL₂ -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open scoped NNReal

namespace Langlands.Endoscopy.SL2

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
local notation "Character" => @Quasicharacter F.Carrier _ T.topology
local notation "AdditiveCharacter" => @UnitaryAdditiveCharacter F.Carrier _ T.topology
local notation "LocalHaar" => @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)

/-- The modified gamma factor at zero for the twisted torus character. -/
def parameterGamma (χ : Character) (ψ : AdditiveCharacter) (μ : LocalHaar) (s : ℂ) : ℂ :=
  letI := T.topology
  letI := borel F.Carrier
  let ξ := T.normalizedAbsPowerCharacter s * χ
  LocalFactor.arthurGamma (lFactor T ξ) (epsilon T ξ ψ μ.measure) 0

/-- The norm character in normalized induction uses this very twist. -/
theorem inducing_power (s : ℂ) (a : F.Carrierˣ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    Shahidi.complexPower (Plancherel.fieldNormUnits F.Carrier) s a =
      T.normalizedAbsPowerCharacter s a := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  apply Units.ext
  rw [Shahidi.complexPower_apply, T.normalizedAbsPowerCharacter_apply,
    ← T.residueNormalizedAbsoluteValue_eq_normalizedAbs]
  let r := LocalField.residueNormalizedAbsoluteValue F.Carrier a
  have hr : 0 < r := (LocalField.residueNormalizedAbsoluteValue F.Carrier).pos a.ne_zero
  change (r : ℂ) ^ s = Complex.exp (s * (Real.log r : ℂ))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, mul_comm]

/-- Shifting the inducing parameter and twisting the character agree. -/
theorem inducing_twist (χ : Character) (s : ℂ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    inducing χ s = inducing (T.normalizedAbsPowerCharacter s * χ) 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  rw [inducing, inducing, Shahidi.complexPower_zero]
  congr 1
  apply MonoidHom.ext
  intro b
  change χ (first _ b) * Shahidi.complexPower (Plancherel.fieldNormUnits F.Carrier) s (first _ b) =
    T.normalizedAbsPowerCharacter s (first _ b) * χ (first _ b) * 1
  rw [inducing_power, mul_one, mul_comm]

/-- The dual diagonal acts with weight `a/b` on the positive root line,
and the inverse weight on the opposite line. The ratio descends modulo scalars. -/
theorem dual_weights (a b : ℂˣ) :
    let d : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, (b : ℂ)]
    let e : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let f : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    d * e = ((a : ℂ) / b) • (e * d) ∧ d * f = ((b : ℂ) / a) • (f * d) := by
  dsimp only
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a.ne_zero, b.ne_zero]

theorem lFactor_twist (χ : Character) (s z : ℂ) :
    letI := T.topology
    lFactor T (T.normalizedAbsPowerCharacter s * χ) z = lFactor T χ (z + s) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have hc : T.normalizedAbsPowerCharacter s * χ = χ * T.normalizedAbsPowerCharacter s := by
    ext a
    simp [mul_comm]
  unfold lFactor
  rw [T.multiplicativeConductor_normalizedAbsPower_mul, hc]
  exact lFactorAt_mul_unramified T _ _ _ _ _ (normalizedAbsPowerCharacter_uniformizer T s) z

theorem parameterGamma_eq (χ : Character) (ψ : AdditiveCharacter) (μ : LocalHaar) (s : ℂ) :
    letI := T.topology
    letI := borel F.Carrier
    parameterGamma T χ ψ μ s =
      LocalFactor.arthurGamma (lFactor T χ) (epsilon T χ ψ μ.measure) s := by
  let := T.topology
  let := borel F.Carrier
  unfold parameterGamma LocalFactor.arthurGamma
  simp only [epsilon_normalizedAbsPower_mul_zero T χ ψ μ, lFactor_twist, zero_add, add_zero]

end Langlands.Endoscopy.SL2
