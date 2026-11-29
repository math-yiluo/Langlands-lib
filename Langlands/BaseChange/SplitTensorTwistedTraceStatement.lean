import Langlands.BaseChange.SplitPlace
import Langlands.BaseChange.TwistedCharacter

/-! # Twisted trace of a split tensor test -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open HarmonicAnalysis (SchwartzBruhat)

universe uF uV

/-- At a split cyclic place with product Haar measure, the forward cyclic shift gives the
twisted trace of a tensor test as the ordinary trace of its ordered convolution.
See Arthur–Clozel, Chapter 1, §5 and §6.3, and Henniart–Lemaire, II.2.8 and II.2.15–16. -/
def SplitTensorTwistedTraceStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n m : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI := generalLinear_t2Space_of_finite F (Fin (m + 1) → F) n
    haveI := generalLinear_locallyCompactSpace_of_finite F (Fin (m + 1) → F) n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (m + 1) → F) n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : MeasurableSpace (GeneralLinear n (Fin (m + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI : BorelSpace (GeneralLinear n (Fin (m + 1) → F)) := ⟨rfl⟩
    ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n (Fin (m + 1) → F))) [μE.IsHaarMeasure],
      IsSplitProductHaar μF μE →
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ)
        (hTensor : IsAdmissible (splitTensorRep (l := m + 1) ρ))
        (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear n F))
        (φ : SchwartzBruhat (GeneralLinear n (Fin (m + 1) → F))),
        (∀ g, φ g = splitTensor (fun i => (ψ i : GeneralLinear n F → ℂ)) g) →
        twistedDistribution μE (splitTensorRep ρ) hTensor
            (splitTensorShift V (m + 1)).toLinearMap φ =
          Character.distribution μF ρ hρ (convolutionProduct μF ψ)

end Langlands.BaseChange
