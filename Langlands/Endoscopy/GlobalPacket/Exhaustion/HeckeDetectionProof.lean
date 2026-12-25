import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeDetection

/-! # From a joint Hecke partition to ordinary detection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v

/-- Fixed vectors persist as the outside level shrinks. The trace on the
whole fibre therefore supplies the larger sum in ordinary detection. -/
theorem heckeDetection : HeckeDetectionStatement.{u,v} := by
  intro hg ho hp hd hl F _ _ X _ _ D Q q hn hc hfull htr σ J V hV f hf ha hsq W hW hw
  obtain ⟨sel, hpart⟩ := hp X D hn hc hfull
  have part := hpart q
  refine ho hg D.reductive X.D σ X.U.K (fun j => (D.level (V j) (hV j)).twist.smooth)
    V (fun j => (f j).val) hf (R := fun _ => ℝ × Q)
    (I := fun j p => fibre D q (V j) (hV j) p)
    (fun j _ i => (D.level (V j) (hV j)).label i.val) W
    (fun j p => operatorTrace (D.operator q p.1 p.2 (includeLevel (f j)))) ha hsq ?_ ?_ hw
  · intro E
    obtain ⟨S, _, hvis⟩ := sel.visible E
    obtain ⟨t, c, hE⟩ := part.exhaustive E
    refine ⟨S, fun j hS => ⟨(t, c), ?_⟩⟩
    apply (part.cover t c (V j) (hV j)).2 ⟨E, hE⟩
    intro hbot
    apply hvis
    apply le_bot_iff.mp
    rw [← hbot]
    intro x hx
    refine ⟨hx.1, fun k hk => hx.2 k ?_⟩
    refine ⟨hk.1, fun p hp => hk.2.1 p (hS hp), fun p _ => ?_⟩
    by_cases hp : p ∈ V j
    · rw [hk.2.1 p hp]
      exact (X.U.K p).one_mem
    exact hk.2.2 p hp
  · rintro j ⟨t, c⟩
    have a := hd hl X D q t c (part.cover t c) (htr t c)
    obtain ⟨R, hR, _⟩ := a.1
    have hs := ((a.2 R).mp hR (V j) (hV j) (f j)).2.1
    rw [(hR (includeLevel (f j))).2] at hs
    exact hs

end Langlands.Endoscopy.GlobalPacket.Exhaustion
