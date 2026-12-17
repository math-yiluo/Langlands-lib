import Langlands.Endoscopy.TateStrip
import Langlands.HarmonicAnalysis.ScalarFourierClosureProof
import Langlands.LocalFactor.Abelian.TateFunctionalEquation
import Langlands.LocalFactor.RankOneStabilityCoset

/-! # The ordinary Tate gamma factor and convergent integrals on the unitary strip -/

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- AGIKMS §2.7 (FE) for a unitary character and `0 < re s < 1`, with the
nonvanishing needed to divide by the gamma factor in Proposition 2.7.3. -/
theorem tateStrip {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) :
    TateStripStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ ψ μ s hχ hself hs₀ hs₁
  have hq : 0 < Real.log (T.residueCardinality : ℝ) :=
    Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one)
  have hs : ConvergesAt T (uniformizerUnit T) χ s := by
    rw [ConvergesAt, hχ, one_mul, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs₀) hq
  have hs' : ConvergesAt T (uniformizerUnit T) χ⁻¹ (1 - s) := by
    rw [ConvergesAt, quasicharacter_inv_coe, norm_inv, hχ, inv_one, one_mul,
      Real.exp_lt_one_iff, Complex.sub_re, Complex.one_re]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hs₁)) hq
  have hreg : GammaRegularAt T χ s :=
    ⟨regularPoint_of_convergesAt T _ χ _ _ hs, regularPoint_of_convergesAt T _ χ⁻¹ _ _ hs'⟩
  have hγ : tateGamma T χ ψ μ s = gammaValue T χ ψ μ ⟨s, hreg⟩ := by
    rw [gammaValue_formula, tateGamma, LocalFactor.ordinaryGamma, mul_div_assoc]
  refine ⟨hreg, hγ, ?_, fun φ => ⟨zeta_integrable T _ (uniformizerUnit_ord T) χ μ φ s hs, ?_, ?_⟩⟩
  · rw [hγ, gammaValue_ne_zero_iff_epsilon]
    exact epsilon_ne_zero T χ ψ μ s
  · obtain ⟨g, hg⟩ := (scalarFourierClosure F.Carrier ψ μ hself).2 φ
    rw [← show (g : F.Carrier → ℂ) = fourierTransform ψ μ φ from funext hg]
    exact zeta_integrable T _ (uniformizerUnit_ord T) χ⁻¹ μ g (1 - s) hs'
  · have ha := (conductorAt_iff T χ _).mpr rfl
    have hdual : lFactor T χ⁻¹ (1 - s) =
        lFactorAt T (uniformizerUnit T) χ⁻¹ (T.multiplicativeConductor χ) (1 - s) := by
      rw [lFactor, (conductorAt_iff T χ⁻¹ _).mp (conductorAt_inv T χ _ ha)]
    have hL : lFactor T χ⁻¹ (1 - s) ≠ 0 := lFactorAt_ne_zero_of_regular T _ _ _ _ hreg.2
    have hfe := fe_strip T _ (uniformizerUnit_ord T) χ ha ψ
      ((additiveConductorAt_iff T ψ _).mpr rfl) μ φ hs hs'
    rw [← hdual, ← div_eq_mul_inv] at hfe
    rw [(div_eq_iff hL).mp hfe, tateGamma, LocalFactor.ordinaryGamma, div_eq_mul_inv]
    unfold epsilon lFactor
    ring

end Langlands.Endoscopy.TateRecovery
