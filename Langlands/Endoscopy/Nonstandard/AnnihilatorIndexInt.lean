import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Langlands.Endoscopy.Nonstandard.AnnihilatorSaturation
import Mathlib.Data.ZMod.QuotientGroup

/-! # The corrected annihilator index for `2ℤ` and `3ℤ` -/

namespace Langlands.Endoscopy.Nonstandard

/-- The two annihilator indices are `2` and `3`, giving `2/3` in the corrected order. -/
theorem annihilatorIndexInt : AnnihilatorIndexIntStatement := by
  unfold AnnihilatorIndexIntStatement
  intro S₁ S₂ D
  have h₁ : S₁.relIndex S₂ = 2 := by simpa using Int.relIndex_zmultiples_mul 2 3
  have h₂ : S₂.relIndex S₁ = 3 := by simpa using Int.relIndex_zmultiples_mul 3 2
  have hc : S₁.Commensurable S₂ := ⟨⟨by simp [h₁]⟩, ⟨by simp [h₂]⟩⟩
  obtain ⟨he, _, _, _, _, _, _, _, _, k₁, k₂, hf⟩ := annihilatorSaturation ℤ S₁ S₂ hc
  have ht : latticeSaturation S₁ = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ⟨2, by decide, ?_⟩
    simp [S₁, Int.mem_zmultiples_iff]
  have hd : D = ⊥ := by
    unfold D
    rw [ht]
    apply eq_bot_iff.mpr
    intro χ hχ
    exact Subgroup.mem_bot.mpr (MonoidHom.ext fun x => hχ x trivial)
  refine ⟨hc, ht, he.symm.trans ht, hd, k₁.trans ?_, k₂.trans ?_, hf, ?_⟩
  · simp [ht, S₁]
  · simp [ht, S₂]
  · simp [relativeIndex, h₁, h₂]

end Langlands.Endoscopy.Nonstandard
