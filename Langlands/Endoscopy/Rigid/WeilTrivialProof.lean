import Langlands.Endoscopy.Rigid.WeilSpecializationStatement
import Langlands.Endoscopy.Rigid.WeilPrescribedChoiceReduction

/-! # The unprimed transfer factor at the trivial rigid inner twist -/

namespace Langlands.Endoscopy.Rigid

universe u

/-- Assuming existence of the prescribed choices, the unprimed Langlands–Shelstad
factor satisfies the stable-conjugacy law in Kaletha's (5.1). -/
theorem rigidFactorWeilTrivial : RigidFactorWeilTrivialStatement.{u} := by
  intro hex F K _ _ _ _ _ _ _ _ _ inv hinv W _ iotaT hiota hsurj
    WF _ _ L D q XG _ _ hXG dG jG xG XH _ _ _ hXH dH jH xH ℓ ζ s
    a₀ _ _ dsc pair art s₀ sH v hpin hd hart Δ γH γG _ _ hchoice hΔ
  obtain ⟨c, hc⟩ := hchoice
  exact rigidFactorTrivial_of_weilChoiceExists hex hinv hiota hsurj hXG hpin.refined a₀ hΔ hc hd hart

end Langlands.Endoscopy.Rigid
