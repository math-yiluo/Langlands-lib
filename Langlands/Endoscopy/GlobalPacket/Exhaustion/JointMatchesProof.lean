import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointMatches

/-! # Combining weighted and occurrence comparisons at a common level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u s a b e v p r g d w

theorem jointMatches : JointMatchesStatement.{u,s,a,b,e,v,p,r,g,d,w} := by
  intro values pure prod span alg levels kernels symkernels adelic partition discrete fixed joint
    ordinary split F _ _ X _ _ D Q q t c hn hc hf n smooth counted A _ _ _ _ _ _ κ H _ _ ho I R Y
    E B Y' hat hexp hclass ha σ O cover invol J ne V _ _ S h test l z trace W hl hs hrankAt hrank
    weighted packet hu hp
  have hπ : ∀ i g x, ‖(O.π i).π g x‖ = ‖x‖ := by
    obtain ⟨j⟩ := ne
    obtain ⟨_, _, _, hmodels⟩ := packet j
    intro i
    obtain ⟨_, R', _, B', he, _⟩ := hmodels i
    exact (congrArg (fun τ : TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ) =>
      ∀ g x, ‖τ.π g x‖ = ‖x‖) he).mpr R'.isometric
  obtain ⟨hmul, hstar⟩ := alg levels kernels symkernels adelic D q t c σ cover invol O.π hπ
  refine ⟨hπ, ?_, ?_, _, span V test trace W hs, ?_⟩
  · intro f g
    obtain ⟨k, _, _, hm, hk⟩ := hmul f g
    exact ⟨k, hm, hk⟩
  · intro f
    obtain ⟨k, _, _, hm, hk⟩ := hstar f
    exact ⟨k, hm, hk⟩
  · rintro f ⟨j, b, hb, rfl, kind⟩
    have hcover := ((partition X D hn hc hf).2 q).cover t c
    have htc := D.operator_traceClass counted q t c
    have hsplit : Selected.SplitAt D q t c H B Y' (h j) :=
      Selected.splitAt_of_ordinary split fixed joint ordinary levels discrete ho (hrankAt j)
        hat hexp hclass hcover htc
    obtain ⟨y, L, hmatch, ht, hz, he⟩ :=
      (weighted j).generators hsplit (hrank j) ha hb kind
    obtain ⟨htr, hzero⟩ := values pure prod O (S j) (test j) (z j) (trace j) (W j) (packet j)
      b hb L ht hz
    exact ⟨S j, h j, l j b, y, Finset.univ.disjSum (S j), L, hl j b, hrankAt j, hmatch,
      hu j, hp j, htr, hzero, he⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
