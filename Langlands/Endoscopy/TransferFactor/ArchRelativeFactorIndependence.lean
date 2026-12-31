import Langlands.Endoscopy.TransferFactor.ArchIndependenceReduction

/-! # Uniqueness of the archimedean relative factor -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- For fixed Weil transfer data, independence of `Δ₀` at each of the two pairs gives
independence of their relative factor (Langlands–Shelstad, Theorem 3.7.A). -/
theorem relativeFactorIndependence : RelativeFactorIndependenceStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    v hd x y g h r r' hg hh hr hr'
  obtain ⟨a, b, ha, hb, rfl⟩ := hr
  obtain ⟨a', b', ha', hb', rfl⟩ := hr'
  have hval := deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hd
  exact congrArg₂ (· / ·) (hval x g a a' hg ha ha') (hval y h b b' hh hb hb')

end Langlands.Endoscopy.TransferFactor.Arch.Weil
