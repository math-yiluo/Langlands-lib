import Langlands.Endoscopy.Cover.Levi.PSpFour
import Mathlib.Data.Finset.Card

/-! # Restriction and orbit sums for the two simple Levis of PSp₄ -/

namespace Langlands.Endoscopy.Cover

namespace PSpFour

private theorem signChange (x y : ℤ) :
    reflection e₁ (fun v => 2 * v.1) (x, y) = (-x, y) := by
  simp [reflection, e₁]
  omega

private theorem swapCoords (x y : ℤ) :
    reflection (e₂ - e₁) (fun v => v.2 - v.1) (x, y) = (y, x) := by
  simp [reflection, e₁, e₂]

private theorem firstCalculation :
    OrbitCalculation e₁ (fun v => 2 * v.1) Prod.snd e₂
      {e₂} {e₂ - e₁, e₂ + e₁} {1, -1} := by
  refine ⟨rfl, ?_, by decide +kernel, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [signChange, signChange, neg_neg]
  · rintro ⟨x, y⟩
    rw [signChange]
    simp [e₂]
    omega
  · exact fun k => ⟨(0, k), rfl⟩
  · rintro ⟨x, y⟩
    simp [e₁]
  · -- Orbit sets, their cardinality, restrictions and sums over each fibre.
    decide +kernel

private theorem secondCalculation :
    OrbitCalculation (e₂ - e₁) (fun v => v.2 - v.1) (fun v => v.1 + v.2) (e₁ + e₂)
      {e₁, e₂} {e₁ + e₂} {1, 2, -1, -2} := by
  refine ⟨rfl, ?_, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [swapCoords, swapCoords]
  · rintro ⟨x, y⟩
    rw [swapCoords]
    simp [e₁, e₂]
    omega
  · rintro ⟨x, y⟩ ⟨u, v⟩
    change x + u + (y + v) = x + y + (u + v)
    omega
  · exact fun k => ⟨(k, 0), add_zero k⟩
  · rintro ⟨x, y⟩
    simp [e₁, e₂]
    omega
  · decide +kernel

end PSpFour

open PSpFour

/-- On the four signed orbits the first Levi loses injectivity under restriction,
while the second loses it under summation. -/
theorem pSpFourExample : PSpFourExampleStatement := by
  -- The size of each image tests injectivity on both signs at once.
  simp only [PSpFourExampleStatement, firstCalculation, secondCalculation, true_and,
    ← Finset.card_image_iff]
  decide +kernel

end Langlands.Endoscopy.Cover
