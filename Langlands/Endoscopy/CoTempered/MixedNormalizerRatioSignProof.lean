import Langlands.Endoscopy.CoTempered.MixedPairFactorRatio
import Langlands.Endoscopy.CoTempered.MixedNormalizedRatio

/-! # The sign of the mixed normalizer quotient -/

namespace Langlands.Endoscopy.CoTempered

universe u

/-- A prescribed holomorphic extension has the same value as the one from parity. -/
theorem mixedNormalizerRatioSign : MixedNormalizerRatioSignStatement.{u} := by
  intro p _ F E lift _ ψ μ _ m d X k ε hpar _ _ _ c₀ hc₀
  obtain ⟨c, hc, h⟩ := MixedSign.normalizer_div_extendsAtZero lift ψ μ X k hpar
  rw [hc₀.unique h]
  exact hc

end Langlands.Endoscopy.CoTempered
