import Langlands.Stabilization.Elliptic.QuasiSplitRealization
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixGroup
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixConjugation
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedModel

/-! # Realization of a prescribed matrix L-group by a quasi-split group -/

namespace Langlands.Stabilization.Elliptic

open QuasiSplitRealization

/-- A closed matrix L-group with continuous homomorphic section and algebraic
reductive dual subgroup admits a quasi-split realization over the number field. -/
theorem quasiSplitRealization : QuasiSplitRealizationStatement := by
  intro F _ _ L hclosed hs ha hu
  obtain ⟨G, ρ, hG, hρ, hr⟩ := exists_matrixGroup L ha hu
  obtain ⟨s, hc, hsec⟩ := hs
  obtain ⟨H, hA, hL, hH, a, ⟨R⟩⟩ := exists_pinnedRepresentation_of_section L ρ hG hρ hr
    (exists_lift_conj ρ hρ hG) s hc hsec
  exact ⟨H, hH, ⟨R.dualModel hclosed ⟨s, hc, hsec⟩ ha hu⟩⟩

end Langlands.Stabilization.Elliptic
