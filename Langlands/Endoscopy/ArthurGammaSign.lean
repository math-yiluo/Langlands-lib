import Langlands.Endoscopy.ArthurGamma

/-! # The sign of the quotient of two modified gamma factors -/

open Filter Topology
namespace Langlands.Endoscopy.LocalFactor

/-- The two reflected germs give the extension of the modified gamma quotient
with sign determined by the difference of their Laurent orders. -/
theorem gammaSign : GammaSignStatement := by
  intro L₁ L₂ D₁ D₂ ε₁ ε₂ f₁ f₂ hf₁ ho₁ hf₂ ho₂ hdual hgamma
  obtain ⟨g₁, hg₁, h₁, e₁⟩ := reflection hf₁ ho₁
  obtain ⟨g₂, hg₂, h₂, e₂⟩ := reflection hf₂ ho₂
  have hm : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hn : g₂ 0 ≠ 0 := h₂ ▸ zpow_ne_zero _ hm
  refine ⟨_, ?_, rfl, fun s => g₁ s / g₂ s, hg₁.div hg₂ hn, ?_, ?_⟩
  · rw [neg_one_zpow_eq_ite]
    split <;> simp
  · simp only [h₁, h₂, zpow_sub₀ hm]
  filter_upwards [hdual, hgamma, e₁, e₂] with s hd hγ hs₁ hs₂
  have hn₂ : ordinaryGamma L₂ D₂ ε₂ s ≠ 0 := hγ.1 ▸ hγ.2
  calc
    arthurGamma L₁ ε₁ s / arthurGamma L₂ ε₂ s =
        (arthurGamma L₁ ε₁ s / ordinaryGamma L₁ D₁ ε₁ s) /
        (arthurGamma L₂ ε₂ s / ordinaryGamma L₂ D₂ ε₂ s) := by
      rw [hγ.1, div_div_div_cancel_right₀ hn₂]
    _ = g₁ s / g₂ s := by
      rw [arthurGamma_div_ordinaryGamma _ _ _ _ hd.1 hγ.2,
        arthurGamma_div_ordinaryGamma _ _ _ _ hd.2 hn₂]
      simpa only [f₁, f₂, sub_eq_add_neg] using congrArg₂ (· / ·) hs₁ hs₂

end Langlands.Endoscopy.LocalFactor
