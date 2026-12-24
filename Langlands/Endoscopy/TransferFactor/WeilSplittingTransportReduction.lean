import Langlands.Endoscopy.TransferFactor.WeilSplittingTransport
import Langlands.Endoscopy.TransferFactor.SplittingChangeTransport

/-! # Conjugators between the Γ-splittings of admissible choices from transports of pinnings

Proof of `Weil.SplittingChangeConjugatorOfTransportStatement`: for the fixed data of
`Weil.IsQuasiSplitTransferData`, the transports of pinnings of
`Weil.SplittingChangeTransportStatement` give the conjugators of
`Weil.SplittingChangeConjugatorStatement` (Langlands–Shelstad (2.6.1), (2.6.2)), by
`isSplittingChangeConjugator_of_twistData` on each side.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- `Weil.SplittingChangeConjugatorOfTransportStatement`: transports of pinnings between the
Γ-splittings of admissible choices give conjugators between them, on the side of `ᴸG` and on the
side of `𝓗`. -/
theorem splittingChangeConjugatorOfTransport :
    SplittingChangeConjugatorOfTransportStatement.{u} := by
  intro htr F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hdata γH γG c sT base baseH dualTorus rootHom rootHomH hsr hc hc'
  obtain ⟨⟨_, δ, g, ω, H₁, H₁', ht, hs⟩, ⟨_, δH, gH, ωH, H₂, H₂', htH, hsH⟩⟩ :=
    htr F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c sT base baseH
      dualTorus rootHom rootHomH hsr hc hc'
  obtain ⟨-, hgal, hgalH, -⟩ := hc.deltaIIITwo
  exact ⟨⟨_, _, isSplittingChangeConjugator_of_twistData hgal H₁ H₁' ht hs c.weilChi⟩,
    ⟨_, _, isSplittingChangeConjugator_of_twistData hgalH H₂ H₂' htH hsH c.weilChi⟩⟩

end Langlands.Endoscopy.TransferFactor.Weil
