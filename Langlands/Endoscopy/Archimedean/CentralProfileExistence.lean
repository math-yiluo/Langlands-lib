import Langlands.Endoscopy.Archimedean.PaleyWienerCentral

/-! # Normalized Paley–Wiener profiles of prescribed exponential type -/

namespace Langlands.Endoscopy.Archimedean.PW

/-- The auxiliary profile of MW IV.1.6 can be chosen at any positive radius. -/
def CentralProfileExistenceStatement : Prop :=
  ∀ (c : ℕ) (r : Radius), ∃ φ : CentralProfile c, φ.radius = r

end Langlands.Endoscopy.Archimedean.PW
