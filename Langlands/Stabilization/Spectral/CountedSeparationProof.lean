import Langlands.Stabilization.Spectral.CountedSeparation
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.Stabilization.Spectral.CanonicalSliceTransferProof
import Langlands.Stabilization.Spectral.SliceSeparationProof
import Langlands.Stabilization.Spectral.SliceTraceClassProof
import Langlands.Stabilization.Spectral.RestrictedSliceProof
import Langlands.Stabilization.Spectral.CharacterTranslateProof
import Langlands.Stabilization.Spectral.ProperRemainderIdentificationProof
import Langlands.Stabilization.Spectral.ProperCoefficientProof
import Langlands.Stabilization.Spectral.ProperSliceSeparationProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.Spectral.EllipticSeparationProof
import Langlands.Stabilization.Spectral.ProperFibreProof
import Langlands.Analysis.TraceNormBoundsProof
import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.Stabilization.Spectral.OrdinarySeparationProof

/-! # From counted discrete spectra to simultaneous separation -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

private theorem inputs : SliceInputs.{u,w,z} where
  induced := inducedSlice
  canonical := canonicalSliceTransfer
  separation := sliceSeparation
  traceClass := sliceTraceClass
  norms := traceNormBounds
  regular := restrictedSlice
  translate := characterTranslate
  level := levelSelectedTranslateEstimate
  identification := properRemainderIdentification
  weights := properCoefficient
  standard := standardAtZero

set_option maxHeartbeats 2600000 in
/-- The compact-level counts give the required selection estimates at every label. -/
theorem countedSeparation : CountedSeparationStatement.{u,w,z} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R h S C R₀ R₁ _ _ L hL V K hK pairs J f htest
    label labels s P radius
  have hcompact : IsCompact (CanonicalSelectedTrace.outside (G := G) L V :
      Set (AdelicGroupPoints F G)) := by
    rw [← hK]
    exact K.isCompact.image continuous_subtype_val
  have hd : DistinctLabels labels V := by
    apply distinctLabels_of_zero_extension
    rintro ⟨i, a, ha, rfl⟩ x hx
    simp only [label, heckeLabel, awayHeckeValue, dite_eq_right hx]
  have rows (j : labels) : HasEllipticSelection R h labels j L V := by
    intro U hU
    exact ⟨R₀.rows B.norm_action B L V hd hcompact hL.2.2 hU,
      fun l => (R₁ l).rows (P.norm_ρP l) B L V hd hcompact hL.2.2 hU⟩
  have applyAt (j : labels) := ellipticSeparation inputs properSliceSeparation fixedRadius
    R h S L hL V K hK pairs f htest j (rows j)
  obtain ⟨_, hT, hW, hf, hs, _, hsum, _⟩ := applyAt s
  refine ⟨hT, hW, hf, hs, fun t => hsum t radius, ?_⟩
  intro j r X rem
  obtain ⟨he, _, _, _, _, _, _, ha⟩ := applyAt j
  have fibre (t : J) := properFibre (inputs.{u,w,z}) R h S L hL V labels j (rows j)
    (htest t) (hf t) (hs t)
  refine ⟨he, fun t i => ((fibre t).1 i).1,
    fun t T W ht hw => ((fibre t).2 T W ht hw).2.1, ?_⟩
  let W := fun i : R.Pair => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)
  intro t
  have hdt := ha P.transferOp W hT hW t
  have hr := ((fibre t).2 P.transferOp W hT hW).2.1
  exact ⟨hdt.1, (R.coefficient_independent standardAtZero h L V s.val j.val (hf t)).trans
    (hdt.2.trans (congrArg (_ + ·) hr))⟩

end Langlands.Stabilization.Spectral
