import Langlands.Endoscopy.SL2Model
import Langlands.Endoscopy.TateStrip
import Langlands.Endoscopy.TateScale
import Langlands.Endoscopy.TateRecoveryExample
import Langlands.Group.GL.UnramifiedCharacter

/-! # Unramified SL₂ tests before and after changing the additive character -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy

universe u

/-- Simultaneous scaling of the ordinary gamma expression. At a pole this is
an identity of representatives, with no assertion about analytic values. -/
theorem TateRecovery.tateGamma_scale {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel F.Carrier
    ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
      (μ : AdditiveHaarMeasure F.Carrier) (a : F.Carrierˣ) (s : ℂ),
      tateGamma T χ (ψ.scale a) (scaledHaar T μ a) s =
        (χ a : ℂ) * absPower a (s - 1 / 2) * tateGamma T χ ψ μ s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  intro χ ψ μ a s
  unfold tateGamma LocalFactor.ordinaryGamma
  rw [epsilon_scale]
  ring

namespace SL2

open TateRecovery

/-- The conductor-zero input to the test exists for every supplied realization. -/
theorem exists_conductorZero_pair {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    ∃ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier),
      T.additiveConductor ψ = 0 ∧ IsSelfDual ψ μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists F T
  let a := uniformizerUnit T ^ (-T.additiveConductor ψ)
  obtain ⟨_, hs⟩ := padicSelfDualMeasureExists F T
  obtain ⟨μ, hμ⟩ := hs (ψ.scale a)
  refine ⟨ψ.scale a, μ, ?_, hμ⟩
  rw [T.additiveConductor_scale]
  simp only [a, Units.val_zpow_eq_zpow_val, T.ord_zpow, uniformizerUnit_ord, mul_one,
    add_neg_cancel]

/-- On the section with Fourier transform of its chart equal to the unit-shell
indicator, the coefficient is `z` and the two Jacquet integrals are `1` and `z⁻¹`. -/
def UnitTestValue {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology) (s : ℂ)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (z : ℂ) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∃ h : IsSelfDual ψ μ,
    let v := test χ s (unitTest ψ μ h).val
    IsSection χ s v ∧ tateGamma T χ ψ μ s = z ∧ z ≠ 0 ∧
      omega ψ μ v = 1 ∧ omega ψ μ (intertwine μ v) = z⁻¹

/-- The pinned coefficient on the strip for conductor-zero data, then for
uniformizer scaling, including the quadratic example at the center. -/
def UnramifiedStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier),
    T.additiveConductor ψ = 0 → IsSelfDual ψ μ →
    let π := uniformizerUnit T
    let ψ' := ψ.scale π
    let μ' := scaledHaar T μ π
    let η := T.unramifiedCharacterContinuous (-1)
    T.additiveConductor ψ' = 1 ∧
    μ.measure (integerRing T) = 1 ∧
    μ'.measure (integerRing T) = ENNReal.ofReal (Real.sqrt (T.residueCardinality : ℝ)⁻¹) ∧
    (∀ (χ : Quasicharacter F.Carrier) (s : ℂ), T.multiplicativeConductor χ = 0 →
      (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → 0 < s.re → s.re < 1 →
      let α := (χ π : ℂ)
      let E := (1 - α * spectralVariable T s) / (1 - α⁻¹ * spectralVariable T (1 - s))
      UnitTestValue T χ s ψ μ E ∧
      UnitTestValue T χ s ψ' μ' (α * spectralVariable T (s - 1 / 2) * E)) ∧
    UnitTestValue T η (1 / 2) ψ μ 1 ∧ UnitTestValue T η (1 / 2) ψ' μ' (-1)

end SL2
end Langlands.Endoscopy
