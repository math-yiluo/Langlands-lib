import Langlands.Endoscopy.CoTempered.InitialFamilySum
import Langlands.Endoscopy.CoTempered.InitialFamilyPresents

/-! # Concatenating presentations by twisted Deligne blocks -/

namespace Langlands.Endoscopy.CoTempered
open Parameter

universe u w

/-- Block sums add the multisets of labels on a common family of bases.
In degree zero the empty multiset gives a presentation. -/
theorem initialFamilySum : InitialFamilySumStatement.{u,w} := by
  intro p _ F E W m ρ
  constructor
  · intro N n k φ φ' Q Δ Γ hsum hΔ hΓ
    obtain ⟨D, rfl, hD⟩ := hΔ.exists_presents
    obtain ⟨G, rfl, hG⟩ := hΓ.exists_presents
    rw [← Multiset.map_add]
    exact (initialFamilyShape_iff_presents φ ρ (D + G)).mpr
      (Presents.congr ((isBlockSum_iff_simConj φ φ' Q).mp hsum) (hD.add hG))
  · intro φ
    exact (initialFamilyShape_iff_presents φ ρ 0).mpr (Presents.zero _)

end Langlands.Endoscopy.CoTempered
