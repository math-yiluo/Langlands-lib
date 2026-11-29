import Langlands.BushnellKutzko.NestedBetaExtensionIntertwining
import Langlands.BushnellKutzko.NestedBetaExtensionTransferStatement
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Transported `β`-extensions from the Heisenberg representations -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW₁ uW₂ uX uY

set_option maxHeartbeats 4000000 in
/-- The statement of BK93 (5.2.7) along nested orders follows from the intertwining clause of
BK93 (5.1.1) for the representation `η₂`. -/
theorem nestedBetaExtensionTransfer_of_heisenberg
    (h : HeisenbergRepresentationStatement.{uF, uV, uW₂, uW₂, uW₂}) :
    NestedBetaExtensionTransferStatement.{uF, uV, uW₁, uW₂, uX, uY} := by
  intro F _ _ _ _ V _ _ ψF hψ S₁ S₂ hb hr₁ hr₂ hs₁ hs₂ href q₁ q₂ θ₂ hθ₂ W₂ _ _ η₂ hη₂ W₁ _ _
    η₁ X _ _ κ₁ hκ₁ Y _ _ κ₂ hκ₂ hE
  have : FiniteDimensional ℂ W₂ := hη₂.1
  obtain ⟨hX, hκ₁s, -, hκ₁I⟩ := hκ₁
  obtain ⟨eκ₂⟩ := hκ₂
  have hY : FiniteDimensional ℂ Y := Module.Finite.equiv eκ₂.toLinearEquiv.symm
  obtain ⟨-, -, hc₂⟩ := h F V ψF hψ S₂ hr₂ hs₂ q₂ θ₂ hθ₂
  obtain ⟨-, -, hsupp₂⟩ := hc₂ W₂ η₂ hη₂
  obtain ⟨k, -, hktriv⟩ := exists_unitFiltration_trivial_of_smooth S₂.chain η₂ hη₂.2.1
  obtain ⟨m₂, -, -, hmJ₂⟩ := exists_unitFiltration_le_simpleGroups S₂.chain S₂.n S₂.b q₂.tail
    ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).1
    ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).2
  refine ⟨hY, ⟨S₂.chain, max k m₂, fun g hg => ?_⟩, ⟨eκ₂⟩, fun y hy => ?_⟩
  · have hgJ : (g : (Module.End F V)ˣ) ∈ simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 :=
      hmJ₂ (S₂.chain.unitFiltration_antitone (le_max_right _ _) hg)
    exact eq_one_of_equiv (k := (⟨g, hgJ⟩ : simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1)) eκ₂
      (hktriv _ (S₂.chain.unitFiltration_antitone (le_max_left _ _) hg))
  · have hy₁ : y ∈ centralizerUnitGroup S₁.b := by rw [← hb]; exact hy
    exact centralizer_intertwines_nested_extension S₁ S₂ hb hr₁ hr₂ hs₁ hs₂ q₁ q₂ href η₂ hη₂.2.1
      hsupp₂.subset κ₁ hκ₁s hκ₁I κ₂ ⟨eκ₂⟩ hE y hy₁

theorem nestedBetaExtensionTransfer :
    NestedBetaExtensionTransferStatement.{uF, uV, uW₁, uW₂, uX, uY} :=
  nestedBetaExtensionTransfer_of_heisenberg
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)

end Langlands.BushnellKutzko
