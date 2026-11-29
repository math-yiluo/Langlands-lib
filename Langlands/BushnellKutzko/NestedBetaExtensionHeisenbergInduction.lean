import Langlands.BushnellKutzko.NestedBetaExtension
import Langlands.BushnellKutzko.NestedBetaExtensionInductionStatement
import Langlands.BushnellKutzko.HeisenbergIntertwiningDimensionProof
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Transporting a `β`-extension along nested orders from the Heisenberg representations -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW₁ uW₂ uX

set_option maxHeartbeats 4000000 in
/-- The statement of BK93 (5.2.5), existence for nested orders, follows from BK93 (5.1.1) in the
universes of the representations involved and of the spaces induced in the proof. -/
theorem nestedBetaExtensionInduction_of_heisenberg
    (h₁ : HeisenbergRepresentationStatement.{uF, uV, uW₁, uW₁, uW₁})
    (h₂ : HeisenbergRepresentationStatement.{uF, uV, uW₂, uW₂, uW₂})
    (h₃ : HeisenbergRepresentationStatement.{uF, uV, uW₁, max uV uW₂, uW₁})
    (h₄ : HeisenbergRepresentationStatement.{uF, uV, uW₂, uV, uW₂})
    (h₅ : HeisenbergRepresentationStatement.{uF, uV, uW₂, max uV uX, uW₂}) :
    NestedBetaExtensionInductionStatement.{uF, uV, uW₁, uW₂, uX} := by
  intro F _ _ _ _ V _ _ ψF hψ S₁ S₂ hb hr₁ hr₂ hs₁ hs₂ href q₁ q₂ θ₁ hθ₁ θ₂ hθ₂ hagree W₁ _ _ η₁
    hη₁ W₂ _ _ η₂ hη₂ X _ _ κ₁ hκ₁
  have : FiniteDimensional ℂ W₁ := hη₁.1
  have : FiniteDimensional ℂ W₂ := hη₂.1
  have : FiniteDimensional ℂ X := hκ₁.1
  have hirr₁ : η₁.IsIrreducible := hη₁.2.2.1
  obtain ⟨-, -, hc₁⟩ := h₁ F V ψF hψ S₁ hr₁ hs₁ q₁ θ₁ hθ₁
  obtain ⟨hscalar₁, hdim₁, hsupp₁⟩ := hc₁ W₁ η₁ hη₁
  obtain ⟨-, -, hc₂⟩ := h₂ F V ψF hψ S₂ hr₂ hs₂ q₂ θ₂ hθ₂
  obtain ⟨hscalar₂, hdim₂, hsupp₂⟩ := hc₂ W₂ η₂ hη₂
  have huniq₁ : ∀ (W' : Type (max uV uW₂)) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W'),
      IsHeisenbergRepresentation S₁.chain S₁.n S₁.b q₁.tail θ₁ ρ → Nonempty (ρ.Equiv η₁) :=
    fun W' _ _ ρ hρ => (h₃ F V ψF hψ S₁ hr₁ hs₁ q₁ θ₁ hθ₁).2.1 W' W₁ ρ η₁ hρ hη₁
  have huniq₂ : ∀ (W' : Type uV) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W'),
      IsHeisenbergRepresentation S₂.chain S₂.n S₂.b q₂.tail θ₂ ρ → Nonempty (ρ.Equiv η₂) :=
    fun W' _ _ ρ hρ => (h₄ F V ψF hψ S₂ hr₂ hs₂ q₂ θ₂ hθ₂).2.1 W' W₂ ρ η₂ hρ hη₂
  have huniq₂' : ∀ (W' : Type (max uV uX)) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W'),
      IsHeisenbergRepresentation S₂.chain S₂.n S₂.b q₂.tail θ₂ ρ → Nonempty (ρ.Equiv η₂) :=
    fun W' _ _ ρ hρ => (h₅ F V ψF hψ S₂ hr₂ hs₂ q₂ θ₂ hθ₂).2.1 W' W₂ ρ η₂ hρ hη₂
  have hline₁ : ∀ y ∈ centralizerUnitGroup S₁.b,
      Module.finrank ℂ (intertwiningSpace η₁ η₁ y) = 1 := by
    intro y hy
    have h := heisenbergIntertwiningDimension F V ψF hψ S₁ hr₁ hs₁ q₁ θ₁ hθ₁ W₁ η₁ hη₁ y
    have hmem : y ∈ ((simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set (Module.End F V)ˣ) *
        (centralizerUnitGroup S₁.b : Set (Module.End F V)ˣ)) *
        (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set (Module.End F V)ˣ) :=
      ⟨1 * y, ⟨1, one_mem _, y, hy, rfl⟩, 1, one_mem _, by group⟩
    simpa only [hmem, ite_true] using h
  have hagree' : ∀ (h : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1)
      (hh : (h : (Module.End F V)ˣ) ∈ simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1),
      θ₁ h = θ₂ ⟨h, hh⟩ := by
    intro h hh
    obtain ⟨h₁', h₂', e⟩ := hagree ⟨h, h.2, hh⟩
    apply Units.ext
    simpa only [mul_one] using e
  obtain ⟨-, -, hκ₁e, hκ₁I⟩ := hκ₁
  exact exists_nested_extension_inducing hψ S₁ S₂ hb hr₁ hr₂ hs₁ hs₂ q₁ q₂ href hθ₁ hθ₂ hagree'
    η₁ η₂ hirr₁ huniq₁ huniq₂ huniq₂' hscalar₁ hscalar₂ hdim₁ hdim₂ hsupp₁ hsupp₂ hline₁ κ₁ hκ₁e
    hκ₁I

theorem nestedBetaExtensionInduction_via_heisenberg :
    NestedBetaExtensionInductionStatement.{uF, uV, uW₁, uW₂, uX} :=
  nestedBetaExtensionInduction_of_heisenberg
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)
    (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties)

end Langlands.BushnellKutzko
