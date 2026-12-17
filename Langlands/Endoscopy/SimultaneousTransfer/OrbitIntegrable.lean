import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction

namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A continuous function on the quotient is integrable if a proper map
sends its nonzero set into a compact set. -/
theorem orbitIntegrable : OrbitIntegrableStatement := by
  intro A _ _ _ _ _ _ _ _ X _ _ H dg m π hπ f hf h
  obtain ⟨K, hK, hmem⟩ := h
  have hc : Continuous f :=
    (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr hf
  have hs : Function.support f ⊆ π ⁻¹' K := fun q hq => hmem q hq
  have ht : tsupport f ⊆ π ⁻¹' K := closure_minimal hs (hK.isClosed.preimage hπ.continuous)
  have : m.ν.Regular := m.compat.regular
  exact hc.integrable_of_hasCompactSupport
    ((hπ.isCompact_preimage hK).of_isClosed_subset (isClosed_tsupport f) ht)

end Langlands.Endoscopy.SimultaneousTransfer
