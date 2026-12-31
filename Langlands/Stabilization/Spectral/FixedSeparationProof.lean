import Langlands.Stabilization.Spectral.FixedSeparation
import Langlands.Stabilization.Spectral.FullSeparationProof
import Langlands.Stabilization.Spectral.SelectedMainProof
import Langlands.Stabilization.Spectral.ProperTraceProof

/-! # Separation at a fixed label from the inducing Levi estimates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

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

private theorem fixedSliceInputs : SliceInputs.{u,w,z} where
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

set_option maxHeartbeats 8000000 in
/-- Estimate the main compression only at the prescribed label, then use
proper-term inversion and the orbit count for the remainder. -/
theorem fixedSeparation : FixedSeparationStatement.{u,w,z} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R
  obtain ⟨hS, h, m, n, _⟩ := fullSeparation.{u,w,z} R
  refine ⟨h, m, n, fun hc => ⟨hS, ?_⟩⟩
  intro S L V s J f htest P r
  let labels : Set (Label F G D.hsmooth) := {s}
  let j : labels := ⟨s, rfl⟩
  have hd : DistinctLabels labels V := fun i k _ _ => Subsingleton.elim i k
  have hL := L.isRestrictedLevel
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have isTest (t : J) : IsAdelicTestFunction F G (f t) := by
    obtain ⟨a, b, ha, hb, he⟩ := htest t
    rw [he]
    exact (restrictedSlice characterTranslate levelSelectedTranslateEstimate S s L.L hL V
      a b ha hb).2.1
  have est (t : J) := properTrace R h hc S L V labels hd j ⟨f t, isTest t⟩
  obtain ⟨hr, hT, hW, hf, hs, ht, hsep⟩ := properSliceSeparation fixedSliceInputs R h S labels j
    L.L hL V f htest (fun t hf => (selectedMain D.hsmooth S hθ L.L hL V (htest t) hf).2 labels)
    (fun t _ i => ((est t).2.2.1 i).1)
  have inv (t : J) (T W) (hT' : R.Realizes h T) (hW' : R.Standard W) :
      let g := fun p => R.mwSum h s L.L V (hf t) p T W
      Integrable g ∧ (∫ p, g p) = R.orbitSum h S s L.L V (hs t) := by
    have H := (est t).2.2.2.choose_spec.2 T W hT' hW'
    refine ⟨H.1, H.2.trans ?_⟩
    refine Finset.sum_congr rfl fun i _ =>
      congrArg (· * operatorTrace (R.fibreOp h S s L.L V (hs t) i)) ?_
    have hw := properCoefficient (R.P i.1) B.θ i.2 i.2.val.out (Quotient.out_eq i.2.val)
    rw [hw.1, (hw.2 leviWeylCount).2, Complex.ofReal_mul, Complex.ofReal_natCast]
    rfl
  refine ⟨hr, hT, hW, hf, hs, ht, fun t i => ((est t).2.2.2.choose_spec.1 i).1, inv, ?_⟩
  let W := fun i : R.Pair => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)
  intro t
  have hdt := hsep P.transferOp W hT hW t
  exact ⟨hdt.1, hdt.2.trans (congrArg (_ + ·) (inv t P.transferOp W hT hW).2)⟩

end Langlands.Stabilization.Spectral
