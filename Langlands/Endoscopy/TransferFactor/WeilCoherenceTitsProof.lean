import Langlands.Endoscopy.TransferFactor.WeilCoherenceTits
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacyProof

/-! # Proof of the coherence of the χ-data embeddings at admissible choices from Tits facts

The proof of `Weil.DeltaIIITwoChoiceCoherenceFromTitsStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilCoherenceTits`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §§2.1, 2.5–2.6, data of `Weil.IsQuasiSplitTransferData`: the coherence of
the χ-data embeddings on both sides. The Galois compatibility of the root pairings and the
Γ-splittings come from the `Δ_III₂` field of the admissible choices, the Tits facts from
`DeltaIIITwoChoiceTitsStatement`; multiplicativity is `chiEmbeddingMultiplicative` and conjugacy
is `chiEmbeddingConjugacy`. -/
theorem deltaIIITwoChoiceCoherenceFromTits :
    DeltaIIITwoChoiceCoherenceFromTitsStatement.{u} := by
  intro hChange hTits F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨hRed, hSL, hRig⟩, hRedH, hSLH, hRigH⟩ :=
    hTits F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨_, hP, hPH, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have := hRed
  have := hRedH
  exact ⟨⟨fun e he => chiEmbeddingMultiplicative L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hSL e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hRig e e' he he'⟩,
    ⟨fun e he => chiEmbeddingMultiplicative D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hSLH e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hRigH e e' he he'⟩⟩

end Langlands.Endoscopy.TransferFactor.Weil
