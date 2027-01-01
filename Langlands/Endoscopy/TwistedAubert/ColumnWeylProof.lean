import Langlands.Endoscopy.TwistedAubert.ColumnWeylStatement
import Langlands.Endoscopy.TwistedAubert.OrbitalCharts
import Langlands.Endoscopy.TwistedAubert.ProperColumnExchange
import Langlands.Representation.RankinSelberg.HighlyRamified.EssentialInput

/-! # Weyl data for an ordered cuspidal induction -/

namespace Langlands.Endoscopy.TwistedAubert
open GLComplex.Columns
universe u v w

set_option maxHeartbeats 2400000 in
/-- Geometric comparison for the Whittaker-normalized action, allowing several
distinct fixed columns in the middle of the inducing list. -/
theorem columnWeyl : ColumnWeylStatement.{u,v,w} := by
  intro p hp E K hK hE c hc n r hn Y L P σ pairs
  let := E.canonicalTopologicalData.topology
  intro ψ hcont _hψ hθ hw ho hinj h
  have hk : L.HasCoarseKernel pairs := by
    by_cases ht : 0 < pairs.t
    · exact L.coarse_kernel pairs c hc hcont hn hθ ho ht h
    · exact L.coarseKernel_of_reversal c hc pairs hn hθ ho (by omega) h hcont
  obtain ⟨ν⟩ := RankinSelberg.HighlyRamified.nonempty_selfDualHaar E ψ
  have hI := sortedIntegrals_of_charts c hc hcont ν L pairs hn hθ hk (L.hasRowCharts ν hn)
  exact ⟨L.weylData_of_placements pairs hn
    (L.properExchange_of_outsideIn pairs c hc hcont hn hθ hw ho h hinj)
    (L.placementComparisons_of_integrals ν pairs hI)⟩

end Langlands.Endoscopy.TwistedAubert
