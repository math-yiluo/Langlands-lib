import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Descent
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Relative

/-! # Continuous cohomological lifting on the absolute global Weil group -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open CentreLattice ClassFieldTheory.Global InducedCentre

attribute [local instance] evaluationTopology

/-- Global surjectivity for the coinduced presentation of the auxiliary quotient. -/
theorem globalZPairLift : GlobalZPairLiftStatement := by
  intro F _ _ c hc h S W _ _ e Γ _ _ _ _ σ _ _ hσ M _ _ _ _ _ ha
  obtain ⟨τ, hτ⟩ := hσ
  obtain ⟨_, _, hgen, _⟩ := hc
  have he : σ = (τ.toMonoidHom.comp S.toGalois.toMonoidHom).comp e.toMulEquiv.toMonoidHom :=
    MonoidHom.ext hτ
  rw [he]
  have := GlobalLift.points_t2 M
  let := Fintype.ofFinite Γ
  apply hasLift_iso
  apply hasLift_global
  intro E q
  exact GlobalLift.relative_lift F E c hgen h q ha

end Langlands.Endoscopy.TwistedTransferFactor
