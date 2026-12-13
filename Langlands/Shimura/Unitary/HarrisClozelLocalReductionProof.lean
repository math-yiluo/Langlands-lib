import Langlands.Shimura.Unitary.HarrisClozelLocalReductionStatement

noncomputable section

open MeasureTheory MeasureTheory.Measure
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace

/-- Choose a trace point, then the association neighbourhood, then the two tests. -/
theorem harrisClozelLocalReduction : HarrisClozelLocalReductionStatement := by
  intro hT hA k _ _ _ _ _ E _ _ _ _ _ _ _ hdim c hc hne n
  have := LocalFieldTopology.generalLinear_t2Space E n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro V _ _ ρ hρ hi I μG _ μU _
  obtain ⟨δ, hδ, hsmall⟩ := hT k E hdim c hc hne n V ρ hρ hi I μG
  obtain ⟨U, ho, hu, hf⟩ := hA k E hdim c hc hne n μG μU δ hδ
  obtain ⟨φ, hs, hr, ht⟩ := hsmall U ho hu
  obtain ⟨f, ha⟩ := hf φ hs
  exact ⟨φ, f, hr, ha, ht⟩

end Langlands.Shimura.ClozelPadicPlace
