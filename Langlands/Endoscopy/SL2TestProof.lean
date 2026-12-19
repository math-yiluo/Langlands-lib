import Langlands.Endoscopy.SL2Test
import Langlands.Endoscopy.SL2TestModel
import Langlands.Endoscopy.SL2ChangeProof
import Langlands.Endoscopy.TateStripProof
import Langlands.Endoscopy.TateRecoveryProof

/-! # The SL₂ local coefficient on test sections in the unitary strip -/

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

/-- AGIKMS Proposition 2.7.3 on the explicit chart tests. The test with
Fourier transform supported on the integral units determines the scalar. -/
theorem testSection {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) :
    TestSectionStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel F.Carrierˣ
  let : BorelSpace F.Carrierˣ := ⟨rfl⟩
  intro χ ψ μ s hχ hself hs₀ hs₁ γ v
  obtain ⟨_, _, hγ, hfe⟩ := tateStrip F T χ ψ μ s hχ hself hs₀ hs₁
  change γ ≠ 0 at hγ
  have hmodel := (testModel F.Carrier χ s).2
  have hinner (φ : SchwartzBruhat F.Carrier) (b : F.Carrier) :
      Integrable (fun x => test χ s φ (chart x * chart b)) μ.measure ∧
      intertwine μ (test χ s φ) (chart b) = (χ (-1) : ℂ) * translatedZeta ψ μ φ χ s b / γ := by
    obtain ⟨hint, _, he⟩ := changeOfVariables F T χ μ s hχ hs₀ φ b
    let φb : SchwartzBruhat F.Carrier := ⟨translate φ b, (translation F.Carrier ψ μ φ b).1⟩
    have hz : translatedZeta ψ μ φ χ s b = γ * zeta T μ.measure (translate φ b) χ s :=
      (padicZeta F T μ (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s)).2.trans (hfe φb).2.2
    refine ⟨hint, (eq_div_iff hγ).mpr ?_⟩
    rw [he, hz, mul_assoc, mul_comm _ γ]
  have hsource (φ : SchwartzBruhat F.Carrier) :
      Integrable (fun b => test χ s φ (chart b) * ψ.complex (-b)) μ.measure ∧
      omega ψ μ (test χ s φ) = fourierTransform ψ μ φ (-1) := by
    have he : (fun b => test χ s φ (chart b) * ψ.complex (-b)) =
        fun b => ψ.complex (b * -1) * φ b := by
      funext b
      rw [(hmodel φ).2.1, mul_neg_one, mul_comm]
    unfold omega
    rw [he]
    exact ⟨fourierIntegrand_integrable ψ μ φ (-1), rfl⟩
  have htarget (φ : SchwartzBruhat F.Carrier) (hφ : SupportedAway (fourierTransform ψ μ φ)) :
      Integrable (fun b => intertwine μ (test χ s φ) (chart b) * ψ.complex (-b)) μ.measure ∧
      γ * omega ψ μ (intertwine μ (test χ s φ)) = omega ψ μ (test χ s φ) := by
    obtain ⟨_, hint, he, ha⟩ := recovery F.Carrier ψ μ φ χ s (-1) hself hχ hφ
    let g := fun b => translatedZeta ψ μ φ χ s b * ψ.complex (-b)
    have hg : Integrable g μ.measure := by
      simpa only [Units.val_neg, Units.val_one, neg_one_mul] using hint
    have hval : (∫ b, g b ∂μ.measure) = fourierTransform ψ μ φ (-1) * (χ (-1) : ℂ)⁻¹ := by
      simpa [g, absPower, AbsoluteValue.map_neg] using he.trans ha
    have hphase : (fun b => intertwine μ (test χ s φ) (chart b) * ψ.complex (-b)) =
        fun b => ((χ (-1) : ℂ) / γ) * g b := by
      funext b
      rw [(hinner φ b).2]
      dsimp only [g]
      ring
    rw [(hsource φ).2, omega, hphase, integral_const_mul, hval]
    refine ⟨hg.const_mul _, ?_⟩
    have hunit := (χ (-1)).ne_zero
    field_simp
  have htest := (unitTest ψ μ hself).property
  have hv : omega ψ μ v = 1 := by
    rw [(hsource _).2, htest.2.2]
    simp
  have hcompare := (htarget _ htest.2.1).2
  have hvγ : γ * omega ψ μ (intertwine μ v) = 1 := hcompare.trans hv
  refine ⟨hγ, ?_, hv, hvγ, ?_⟩
  · intro φ hφ
    exact ⟨(hmodel φ).1, hinner φ, (hsource φ).1, (htarget φ hφ).1, (htarget φ hφ).2,
      (hsource φ).2⟩
  · intro c
    constructor
    · intro hc
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hvγ)
        ((hc _ htest.2.1).trans hcompare.symm)
    · rintro rfl φ hφ
      exact (htarget φ hφ).2

end Langlands.Endoscopy.SL2
