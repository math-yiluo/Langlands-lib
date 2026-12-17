import Langlands.Covering.KazhdanPatterson.KPSectionCartanCriterion
import Langlands.Covering.KazhdanPatterson.KPSectionTraceReplacement

/-! # Spherical orbital transfer for the tame Kazhdan–Patterson cover -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory
open scoped NNReal

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- Flicker–Kazhdan, Theorem 19, for all tori in the regular power locus. -/
theorem kpSphericalOrbitalTransfer : KPSphericalOrbitalTransferStatement := by
  apply kpSphericalOrbitalTransfer_of_traceReplacement
  intro p _ E _ r n _ _ hn κ H c D hD ε ϖ b hζ hn1 hH hκ hnp hϖ hgen hr
    K _ _ _ hζK C v e P he he' _ _ m _ α _ x hx w hw A
  exact KPArchRadial.sectionTraceReplacement E D hD ϖ b e P m A he he' hw hζ hn1 hH hκ hnp hϖ hgen α
    ((n : ℂ) * kpSectionSplitScale n α)

end Langlands.KazhdanPatterson
