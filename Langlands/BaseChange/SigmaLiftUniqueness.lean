import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.SigmaLiftUniquenessStatement
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedCharacterSeparation

/-! # Uniqueness of σ-lifts -/

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory

/-- Two irreducible admissible σ-lifts of the same base representation over a cyclic
algebra are isomorphic (Henniart–Lemaire 2011, II.2.9, Remarque (2)). -/
theorem sigmaLiftUniqueness.{u, v, uV, uW, uW'} :
    SigmaLiftUniquenessStatement.{u, v, uV, uW, uW'} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hcyc
  have : Module.Finite F E := hcyc.1
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro V _ _ π hπ _ W _ _ ρ hρ hρi W' _ _ ρ' hρ' hρ'i A A' c c' hA hA'
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  let μF : Measure (GeneralLinear n F) := Measure.haar
  let μE : Measure (GeneralLinear n E) := Measure.haar
  have : μF.IsHaarMeasure := by dsimp [μF]; infer_instance
  have : μE.IsHaarMeasure := by dsimp [μE]; infer_instance
  let ratio := c / c'
  have hprop (φ : SchwartzBruhat (GeneralLinear n E)) (hφ : IsSigmaRegularSupported σ l φ) :
      twistedDistribution μE ρ hρ A.toLinearMap φ =
        ratio * twistedDistribution μE ρ' hρ' A'.toLinearMap φ := by
    obtain ⟨f, -, hf⟩ := (regularTransfer.{u, v} F E σ l n hcyc μF μE).1 φ hφ
    rw [hA.2 μF μE φ f hf, hA'.2 μF μE φ f hf]
    change _ = (c / c') * _
    rw [← mul_assoc, div_mul_cancel₀ c hA'.1]
  obtain ⟨Θ, hΘ, hloc⟩ := twistedCharacterLocalIntegrability.{u, v, uW} F E σ l n hcyc ρ hρ hρi A
  obtain ⟨Θ', hΘ', hloc'⟩ :=
    twistedCharacterLocalIntegrability.{u, v, uW'} F E σ l n hcyc ρ' hρ' hρ'i A'
  obtain ⟨hregOpen, hregConull⟩ := sigmaRegularOpenConull.{u, v} F E σ l n hcyc
  have hpoint (δ : GeneralLinear n E) (hδ : IsSigmaRegular σ l δ) : Θ δ = ratio * Θ' δ := by
    have hvalue := (hΘ.hasTwistedCharacterValue (hloc δ hδ)) μE
    obtain ⟨U, hU, hδU, hvalue'⟩ := (hΘ'.hasTwistedCharacterValue (hloc' δ hδ)) μE
    refine hvalue.unique ⟨U ∩ {x | IsSigmaRegular σ l x}, hU.inter hregOpen, ⟨hδU, hδ⟩, ?_⟩
    intro φ hφ
    rw [hprop φ (fun x hx => (hφ hx).2), hvalue' φ (fun x hx => (hφ hx).1), mul_assoc]
  have hae : ∀ᵐ δ ∂μE, Θ δ = ratio * Θ' δ := (ae_iff.mpr (hregConull μE)).mono hpoint
  apply nonempty_equiv_of_sigmaTwistedDistributions_proportional hcyc μE hρ hρ' hρi hρ'i A A' ratio
  intro φ
  rw [(hΘ μE).2 φ, (hΘ' μE).2 φ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hae] with δ hδ
  rw [hδ, mul_left_comm]

end Langlands.BaseChange
