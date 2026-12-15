import Langlands.Endoscopy.Real.ComponentCharacterExtensionProof
import Langlands.Endoscopy.Real.OuterCosetTwist

/-! # Independence of weighted coset evaluations under equivariant matching -/

namespace Langlands.Endoscopy.Real

universe uC uA uG uV

/-- Equivariance makes the unique twist between labels a simultaneous twist
of the matched pairs, so their weighted evaluations agree. -/
theorem outerCosetIndependence : OuterCosetIndependenceStatement.{uC, uA, uG, uV} := by
  intro C _ _ A _ G _ V _ _ q η α π hq hcard M hM
  obtain ⟨hext, htwist⟩ := componentCharacterExtension q hq hcard η
  refine ⟨hext.map M, ?_⟩
  intro ρ σ
  obtain ⟨χ, hχ, huniq⟩ := htwist ρ σ
  have hmatch : (M ρ).twist χ = M σ := (hM ρ χ).symm.trans (congrArg M hχ)
  refine ⟨⟨χ, ⟨hχ, hmatch⟩, fun ψ hψ => huniq ψ hψ.1⟩, ?_⟩
  intro s
  simpa only [hχ, hmatch] using outerCosetTwist ρ (M ρ) χ s

end Langlands.Endoscopy.Real
