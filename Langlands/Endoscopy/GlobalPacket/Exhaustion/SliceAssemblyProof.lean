import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAssembly

/-! # The discrete comparison from local transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe s v p r g d w m n

theorem sliceAssembly : SliceAssemblyStatement.{s,v,p,r,g,d,w,m,n} := by
  intro h F _ _ K _ _ _ U N G A _ _ _ _ _ κ H _ _ I R J B Y O D cover invol slices
  let _ := D.height
  have hm (ψ : LinearParameters U N) : (O ψ).Matches G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
      H (I (G.P.t ψ)) B (Y (G.P.t ψ)) := by
    obtain ⟨S₀, L, P, haar, T, complete, real, unique, pair, hi⟩ := slices ψ
    have ht := G.P.t_nonneg ψ
    have hid := h.transfer h.factors h.bounds G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
      H B (Y (G.P.t ψ)) (O ψ) L P haar T cover complete hi
    exact h.matchesAt h.products h.factors h.operators h.action h.range h.bounds h.trace
      h.joint h.values h.pureFactors h.productTrace h.span h.algebra h.levels h.kernels h.symmetric
      h.tests h.partition h.discrete h.fixed h.jointTrace h.ordinary h.split G.D G.T.transfer.val
      (G.P.t ψ) (G.P.c ψ) D.frame D.characters D.full D.frame.spectrum H D.ordinary (I (G.P.t ψ))
      (R (G.P.t ψ)) (G.invariant (G.P.t ψ)) B (Y (G.P.t ψ)) (D.trace _ ht) (D.classes _ ht)
      (D.comparison _ ht) D.admissible G.σ (O ψ) cover invol P haar T real
      (fun j => D.radius _ (T.admissible j) _ ht) hid unique pair
  have hk := (h.symmetric h.levels h.kernels G.D.atInfinity.1.smooth G.X.D G.D.central
    G.D.ordinary G.σ G.X.U.K G.X.levels cover invol).2.2
  let V := fun j : LevelTest G.X.D G.σ G.X.U.K => j.1
  let k := fun j : LevelTest G.X.D G.σ G.X.U.K => (⟨j.2.val, j.2.property.2⟩ : G.X.D.symmetric G.σ)
  refine ⟨hm, h.assemble h.packet h.matching h.equivalence h.sum h.hecke h.projection
    h.partition h.levels h.discrete h.fixed h.jointTrace h.ordinary h.split h.exhaustion
    h.multiplicity G D.injective D.exhaustive D.frame.common D.characters D.full D.frame.spectrum
    H D.ordinary I R B Y O V k hk ?_⟩
  intro ψ
  have ht := G.P.t_nonneg ψ
  exact ⟨D.trace _ ht, D.classes _ ht, D.comparison _ ht, hm ψ⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
