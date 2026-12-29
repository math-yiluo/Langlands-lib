import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence
import Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero

/-! # Transitivity of the quasi-split relative factor -/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad 4.1.A for the relative factor defined by quotients of `deltaZero`. -/
theorem relativeFactorTransitivity : RelativeFactorTransitivityStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    v hd x y z g h k r s t hg hh hk hr hs ht
  obtain ⟨a, b, ha, hb, rfl⟩ := hr
  obtain ⟨b', c, hb', hc, rfl⟩ := hs
  obtain ⟨a', c', ha', hc', rfl⟩ := ht
  have hval := deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hd
  have hn : deltaZero D q a₀ dsc pair s₀ sH v h b ≠ 0 := by
    have hpart := deltaQuasiSplitPart_ne_zero D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hd hh hb
    unfold deltaQuasiSplitPart at hpart
    obtain ⟨hm, hIV⟩ := mul_ne_zero_iff.mp hpart
    obtain ⟨h12, h32⟩ := mul_ne_zero_iff.mp hm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h12 (Units.ne_zero _)) h32) hIV
  rw [hval x g a' a hg ha' ha, hval y h b' b hh hb' hb, hval z k c' c hk hc' hc,
    ← mul_div_assoc, div_mul_cancel₀ _ hn]

end Langlands.Endoscopy.TransferFactor.Weil
