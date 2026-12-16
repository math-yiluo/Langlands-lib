import Langlands.Ngo.Support.OccurrenceRange
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Endpoint argument for the support inequality -/

namespace Langlands.Ngo.Support

/-- Reflection and the amplitude bound control the last occurrence and force
ordinary degree `2 * d` when `s - z = δ`. -/
theorem occurrenceRange : OccurrenceRangeStatement := by
  intro occ s z d δ hfin hne hrefl hbound hwidth
  have hmax := Int.csSup_mem hne hfin.bddAbove
  have hmin := Int.csInf_mem hne hfin.bddBelow
  have hsum : sInf occ + sSup occ = 2 * (s + d) := by
    have h₁ := csInf_le hfin.bddBelow (hrefl _ hmax)
    have h₂ := le_csSup hfin.bddAbove (hrefl _ hmin)
    omega
  unfold amplitude at hwidth
  have hlower : s + d + (d - δ) ≤ sSup occ := by omega
  have hupper := hbound _ hmax
  refine ⟨hmax, hsum, hlower, hupper, by omega, ?_⟩
  intro heq
  rw [show z + 2 * d = sSup occ by omega]
  exact hmax

end Langlands.Ngo.Support
