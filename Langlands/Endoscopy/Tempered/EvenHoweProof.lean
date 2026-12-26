import Langlands.Endoscopy.Tempered.EvenHoweStatement
import Langlands.Endoscopy.Tempered.EvenNilContractionProof
import Langlands.Endoscopy.Tempered.UnitaryHoweProof

/-! # Local Fourier bounds from the even orthogonal contraction -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open Generic Tempered

universe v

set_option maxHeartbeats 800000 in
/-- The local Fourier bounds for the even special orthogonal group: the
contraction subgroup of `evenNilContraction` gives the shell hypothesis
through `matrixShell`, and `matrixHowe` concludes with the chart
properties from `matrixMixedChart`. -/
theorem evenHowe : EvenHoweStatement.{v} := by
  intro F _ _ _ _ _ m d G Y e β h₀ h₁ he hb
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := evenLinearAdjoint m d
  intro _ _ _ _ _ _ _ _ _ μ _ _ ψ hs hn dY t V _ _ π hπ Q ht hir hQ
  obtain ⟨L, ho, hc, hL⟩ := evenNilContraction F m d
  obtain ⟨hm, heq⟩ := matrixMixedChart (evenPoints m d) (lieSpace m d)
    (fun _ _ => rfl) e h₀ he
  exact matrixHowe G Y (fun _ _ => rfl) e hm heq hb μ ψ hs hn dY t π hπ Q ht hir hQ
    (matrixShell G Y (fun _ _ => rfl) e h₀ h₁ he L ho hc hL)

end Langlands.Endoscopy.EvenOrthogonal
