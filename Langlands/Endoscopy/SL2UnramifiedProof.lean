import Langlands.Endoscopy.SL2Unramified
import Langlands.Endoscopy.SL2TestProof
import Langlands.Global.Factors.HeckeFiniteEpsilon
import Langlands.LocalFactor.Abelian.EulerTestShells

/-! # The unramified SL₂ coefficient and its quadratic sign -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery Langlands.Global.HeckeFunctionalEquation

namespace Langlands.Endoscopy.SL2

universe u

/-- The test for each self-dual pair gives the corresponding unramified coefficient. -/
theorem unramified {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : UnramifiedStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel F.Carrierˣ
  let : BorelSpace F.Carrierˣ := ⟨rfl⟩
  intro ψ μ hψ hμ
  let π := uniformizerUnit T
  have hmass : μ.measure (integerRing T) = 1 :=
    selfDualHaar_integerRing_eq_one T ψ ⟨μ, hμ⟩ hψ
  have hμ' := scaledHaar_isSelfDual T ψ μ π hμ
  have strip (χ : Quasicharacter F.Carrier) (s : ℂ) (hχ : T.multiplicativeConductor χ = 0)
      (hu : ∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) (hs : 0 < s.re) (hs' : s.re < 1) :
      let α := (χ π : ℂ)
      let E := (1 - α * spectralVariable T s) / (1 - α⁻¹ * spectralVariable T (1 - s))
      UnitTestValue T χ s ψ μ E ∧
        UnitTestValue T χ s (ψ.scale π) (scaledHaar T μ π) (α * spectralVariable T (s - 1 / 2) * E) := by
    have evaluate (ξ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
        (hν : IsSelfDual ξ ν) (z : ℂ) (hz : tateGamma T χ ξ ν s = z) :
        UnitTestValue T χ s ξ ν z := by
      subst z
      obtain ⟨hne, hall, hω, hJ, _⟩ := testSection F T χ ξ ν s hu hν hs hs'
      have hsec := (hall _ (unitTest ξ ν hν).property.2.1).1
      refine ⟨hν, hsec, rfl, hne, hω, ?_⟩
      apply mul_left_cancel₀ hne
      rw [hJ, mul_inv_cancel₀ hne]
    have hγ : tateGamma T χ ψ μ s = (1 - (χ π : ℂ) * spectralVariable T s) /
        (1 - (χ π : ℂ)⁻¹ * spectralVariable T (1 - s)) := by
      have hε : epsilon T χ ψ μ.measure s = 1 :=
        epsilon_eq_one_of_conductors_eq_zero T χ ψ ⟨μ, hμ⟩ hχ hψ s
      simp only [tateGamma, LocalFactor.ordinaryGamma, hε, one_mul, lFactor, lFactorAt,
        multiplicativeConductor_inv_eq, hχ, ite_true, inv_div_inv, quasicharacter_inv_apply,
        Units.val_inv_eq_inv_val, π]
    refine ⟨evaluate ψ μ hμ _ hγ, evaluate _ _ hμ' _ ?_⟩
    rw [tateGamma_scale, hγ, absPower_uniformizer]
  refine ⟨?_, hmass, ?_, strip, ?_⟩
  · rw [T.additiveConductor_scale, hψ, uniformizerUnit_ord, zero_add]
  · rw [scaledHaar_measure, Measure.smul_apply, hmass, ENNReal.smul_def, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, T.normalizedAbsUnits_coe,
      uniformizerUnit_coe, T.normalizedAbs_uniformizer, zpow_neg_one]
  · let η := T.unramifiedCharacterContinuous (-1)
    have hη : T.multiplicativeConductor η = 0 := by
      apply (T.multiplicativeConductor_eq_zero_iff η).mpr
      intro a ha
      change T.unramifiedCharacter (-1) a = 1
      simp [T.unramifiedCharacter_apply, PadicField.TopologicalData.ord, ha]
    have hπ : (η π : ℂ) = -1 := by
      change (T.unramifiedCharacter (-1) (uniformizerUnit T) : ℂ) = -1
      rw [T.unramifiedCharacter_apply, uniformizerUnit_ord, zpow_one]
      rfl
    have hv := strip η (1 / 2) hη (T.norm_unramifiedCharacter (-1) (by simp))
      (by norm_num) (by norm_num)
    dsimp only at hv
    rw [hπ, inv_neg, inv_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at hv
    -- Nonvanishing of the first coefficient justifies cancellation in the ratio.
    have hne := hv.1.choose_spec.2.2.1
    have hd := (div_ne_zero_iff.mp hne).2
    rw [div_self hd, sub_self, show spectralVariable T 0 = 1 by simp [spectralVariable],
      mul_one, mul_one] at hv
    exact hv

end Langlands.Endoscopy.SL2
