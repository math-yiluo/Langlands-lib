import Langlands.Representation.RealReductive.HasTraceUniqueStatement

/-! # Uniqueness of the trace at a test function -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Two trace witnesses for the same subgroup integral have the same trace. -/
theorem hasTraceUnique : HasTraceUniqueStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π H _ _ μ f c c' h h'
  obtain ⟨T, _, hT, hIntegral⟩ := h
  obtain ⟨T', _, hT', hIntegral'⟩ := h'
  have he : T = T' :=
    ContinuousLinearMap.ext fun x => (hIntegral x).2.trans (hIntegral' x).2.symm
  rw [← hT, he, hT']

end Langlands.RealReductive
