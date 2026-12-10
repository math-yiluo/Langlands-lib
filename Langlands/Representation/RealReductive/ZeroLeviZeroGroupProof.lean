import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.ZeroLeviZeroGroupStatement

/-!
# The group `⁰M` of the zero Levi

A continuous real character on the zero Levi extends to the Levi by composing
with its `M`-component map.
-/

namespace Langlands.RealReductive

universe u v

/-- The zero Levi is its own zero group. -/
theorem zeroLeviZeroGroup : ZeroLeviZeroGroupStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P
  apply eq_top_iff.mpr
  intro m _
  apply P.zeroLevi.mem_zeroGroup.mpr
  intro χ hχ
  obtain ⟨hmL, hmχ⟩ := m.property
  let l : P.leviSubgroup := ⟨m.val, hmL⟩
  have hl : P.zeroLeviPart l = m := by
    apply Subtype.ext
    simpa only [P.splitPartExp_zero, mul_one] using
      P.zeroLeviPart_mul_splitPartExp_of_mem (m := l) m.property 0
  have h : χ (P.zeroLeviPart l) ^ 2 = 1 :=
    hmχ (χ.comp P.zeroLeviPart) (hχ.comp P.continuous_zeroLeviPart)
  simpa only [hl] using h

end Langlands.RealReductive
