import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.Representation.Hecke.TestFunction
import Langlands.HarmonicAnalysis.ScalarFourierClosureProof
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof
import Langlands.HarmonicAnalysis.PadicSelfDualMeasureExistsProof

/-! # An integral-unit test for Fourier recovery -/

noncomputable section

open MeasureTheory
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

variable {F : Type u} [Field F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [TotallyDisconnectedSpace F] [MeasurableSpace F] [BorelSpace F]
  (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)

/-- A nonzero test with transform equal to the indicator of the integral units.
This shell is stable under negation, so its positive and inverse transforms agree. -/
def unitTest (h : IsSelfDual ψ μ) :
    {φ : SchwartzBruhat F // φ ≠ 0 ∧ SupportedAway (fourierTransform ψ μ φ) ∧
      fourierTransform ψ μ φ = {x : F | ValuativeRel.valuation F x = 1}.indicator
        (fun _ => (1 : ℂ))} := by
  let U := {x : F | ValuativeRel.valuation F x = 1}
  have ho : IsClopen U := by
    simpa only [Valuation.restrict_eq_one_iff] using
      (ValuativeRel.valuation F).isClopen_sphere (r := 1) one_ne_zero
  have hc : IsCompact U :=
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).of_isClosed_subset
      ho.isClosed (fun _ hx => hx.le)
  let f := Hecke.TestFunction.characteristic ho hc
  have hf : fourierIntegral ψ μ f ∈ schwartzBruhatSubmodule F := by
    obtain ⟨g, hg⟩ := (scalarFourierClosure F ψ μ h).2 f
    rw [← show (g : F → ℂ) = fourierIntegral ψ μ f from funext hg]
    exact g.property
  let φ : SchwartzBruhat F := ⟨_, hf⟩
  have he : fourierTransform ψ μ φ = (f : F → ℂ) := by
    funext x
    change fourierIntegral ψ μ (fourierTransform ψ μ f) x = f x
    rw [(h f).2 x]
    simp [f, U, Set.indicator]
  refine ⟨φ, ?_, ?_, he⟩
  · intro hz
    have h1 := congrFun he 1
    simp [hz, f, U] at h1
  · rw [he]
    refine ⟨SchwartzBruhat.hasCompactSupport f, ?_⟩
    rw [tsupport, Hecke.TestFunction.support_characteristic ho hc, ho.isClosed.closure_eq]
    simp [U]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- Applying the recovery assertion at `a = 1` yields the value `1` for all `s`. -/
example (h : IsSelfDual ψ μ) (χ : Quasicharacter F) (hχ : ∀ x : Fˣ, ‖(χ x : ℂ)‖ = 1)
    (s : ℂ) (hr : RecoveryStatement F ψ μ (unitTest ψ μ h).val χ s 1) :
    (∫ b, translatedZeta ψ μ (unitTest ψ μ h).val χ s b * ψ.complex b ∂μ.measure) = 1 := by
  obtain ⟨_, _, he, ha⟩ := hr h hχ (unitTest ψ μ h).property.2.1
  have hval := he.trans ha
  simpa [(unitTest ψ μ h).property.2.2, absPower] using hval

/-- On a supplied p-adic realization the comparison applies directly to the
translated test, including the inverse and the shift of the spectral parameter. -/
example {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (T : K.TopologicalData)
    (hc : PadicZetaStatement K T) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    letI : BorelSpace K.Carrier := ⟨rfl⟩
    letI := borel K.Carrierˣ
    ∀ (ψ : UnitaryAdditiveCharacter K.Carrier) (μ : AdditiveHaarMeasure K.Carrier)
      (φ : SchwartzBruhat K.Carrier) (χ : Quasicharacter K.Carrier) (s : ℂ) (b : K.Carrier),
      translatedZeta ψ μ φ χ s b = LocalFactor.PadicAbelian.zeta T μ.measure
        (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  let : BorelSpace K.Carrier := ⟨rfl⟩
  intro ψ μ φ χ s b
  exact (hc μ (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s)).2

/-- The field, character, self-dual measure and nonzero test can all be realized
on the rational p-adic field without assuming a recovery identity. -/
example (p : ℕ) [Fact p.Prime] :
    letI := borel (Padic p)
    letI : BorelSpace (Padic p) := ⟨rfl⟩
    ∃ ψ : UnitaryAdditiveCharacter (Padic p), ∃ μ : AdditiveHaarMeasure (Padic p),
      IsSelfDual ψ μ ∧ ∃ φ : SchwartzBruhat (Padic p),
        φ ≠ 0 ∧ SupportedAway (fourierTransform ψ μ φ) := by
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists (PadicField.rational p)
    (PadicField.rationalTopologicalData p)
  obtain ⟨_, hs⟩ := padicSelfDualMeasureExists (PadicField.rational p)
    (PadicField.rationalTopologicalData p)
  obtain ⟨μ, h⟩ := hs ψ
  let T := PadicField.rationalTopologicalData p
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel (PadicField.rational p).Carrier
  let : BorelSpace (PadicField.rational p).Carrier := ⟨rfl⟩
  let φ := unitTest ψ μ h
  exact ⟨ψ, μ, h, φ.val, φ.property.1, φ.property.2.1⟩

end Langlands.Endoscopy.TateRecovery
