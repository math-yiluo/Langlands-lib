import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof
import Langlands.Endoscopy.Weighted.OrbitIntegrabilityProof
import Langlands.Endoscopy.Weighted.RadicalTermsProof

/-! # Modified heights and the generic limit from extremal vectors: proofs -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t m e

attribute [local instance] radicalTop radicalMeasurable

/-- The limit follows from the coordinate condition and the single-chart reduction. -/
theorem extremalLimit_of (hC : ExtremalCoordinatesStatement.{t,m,e})
    (hR : ChartReductionStatement.{t,m,e}) : ExtremalLimitStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S hsep R D C hK E _ _ _ Φ a hΦ ha A V w hrea hden hbd
  obtain ⟨B, hB⟩ := hC F I S (dense_positions hsep) R D C hK E Φ a A V w hrea hden hbd
  obtain ⟨hint, g, hg, hgen⟩ := hR F I S R D (C.relist B) E Φ a hΦ ha (A.relist B) hB
  exact ⟨hint, radicalLimit F I S hsep D A.deformation ⟨g, hg, hgen⟩⟩

theorem extremalLimit : ExtremalLimitStatement.{t,m,e} :=
  extremalLimit_of extremalCoordinates chartReduction

theorem extremalHeights : ExtremalHeightsStatement.{t,m,e} :=
  ⟨symmetricPower, extremalCoordinates, extremalLimit⟩

end Langlands.Endoscopy.Weighted.Unramified
