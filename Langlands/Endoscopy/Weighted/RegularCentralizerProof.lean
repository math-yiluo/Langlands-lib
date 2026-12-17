import Langlands.Endoscopy.Weighted.RegularCentralizer

/-! # Restricting the component index to the Levi -/

namespace Langlands.Endoscopy.Weighted

/-- The full stabilizer centralizes the defining subgroup of the Levi, so
restricting to the Levi preserves each divisor in the transfer sum. -/
theorem regularCentralizer : RegularCentralizerStatement := by
  intro G X R _ _ B A M δ H hM hA hcomm hH
  have hle (r : R) : B.centralizer (δ r) ≤ M := by
    rw [hM]
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    exact congrArg Subtype.val (hcomm r ⟨a, hA r ha⟩ ⟨x, hx⟩).eq
  have hindex (r : R) := Subgroup.relIndex_subgroupOf (H := H r) (hle r)
  constructor
  · intro r
    exact ⟨hle r, Subgroup.map_subgroupOf_eq_of_le (hle r),
      Subgroup.map_subgroupOf_eq_of_le ((hH r).trans (hle r)), (hindex r).symm⟩
  · intro Δ J
    unfold transferredRegularSum
    exact Finset.sum_congr rfl fun r _ => by rw [hindex r]

end Langlands.Endoscopy.Weighted
