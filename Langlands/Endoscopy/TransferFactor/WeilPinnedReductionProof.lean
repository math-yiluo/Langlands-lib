import Langlands.Endoscopy.TransferFactor.WeilPinnedReduction

/-! # Proof of the pinned realizations of the splittings of admissible choices from repinning

The proof of `Weil.DeltaIIITwoChoicePinnedFromRepinStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilPinnedReduction`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §§1.3, 2.6, data of `Weil.IsQuasiSplitTransferData`: the splittings of
admissible choices are realized by pinned dual groups. The pinned dual groups `Ĝ`, `Ĥ` of the
fields `dualG`, `dualH` of the data, the equivalences of `DeltaIIITwoChoiceRootDatumStatement`
(with `IsCompatibleDualTori` to pass from `jH ∘ ℓ^*` to `jG`) and the dual splittings of the
`Δ_III₂` field of the choices are the inputs of `Cover.PinnedDualGroup.RepinStatement`. -/
theorem deltaIIITwoChoicePinnedFromRepin : DeltaIIITwoChoicePinnedFromRepinStatement.{u} := by
  intro hRepin hRD F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨eG, hG⟩, eH, hH'⟩ :=
    hRD F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨jG, x₀, Ĝ, -, hjG, -, -, hcompat⟩ := hData.dualG
  obtain ⟨xH, hH, Ĥ, -, hjH, -, -⟩ := hData.dualH
  obtain ⟨_, -, -, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have hTG : ∀ t, c.dualTorus t =
      Ĝ.torusEmbedding (t.comp eG.weightMap.toAddMonoidHom.toMultiplicative) := by
    intro t
    have h := hcompat.torus (t.comp eG.weightMap.toAddMonoidHom.toMultiplicative)
    rw [hjG] at h
    rw [hG t]
    exact h
  have hTH : ∀ t, c.dualTorus t =
      Ĥ.torusEmbedding (t.comp eH.weightMap.toAddMonoidHom.toMultiplicative) := by
    intro t
    rw [hH' t, ← hjH]
    rfl
  obtain ⟨hRed, Ĝc, hGc, hxGc⟩ :=
    hRepin F K _ _ _ _ _ _ c.rootDatum c.base W L.toMatrixLGroup Ĝ eG c.dualTorus c.rootHom hTG
      (fun i hi => ⟨hS.root_hom i hi, hS.root_injective i hi⟩)
  obtain ⟨hRedH, Ĥc, hHc, hxHc⟩ :=
    hRepin F K _ _ _ _ _ _ c.rootDatumH c.baseH W ⟨L.n, D.group, hH⟩ Ĥ eH c.dualTorus c.rootHomH
      hTH (fun i hi => ⟨hSH.root_hom i hi, hSH.root_injective i hi⟩)
  exact ⟨⟨hRed, Ĝc, hGc, hxGc⟩, hRedH, hH, Ĥc, hHc, hxHc⟩

end Langlands.Endoscopy.TransferFactor.Weil
