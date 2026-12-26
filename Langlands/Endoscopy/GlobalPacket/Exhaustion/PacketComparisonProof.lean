import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketComparison
import Langlands.Analysis.OperatorTraceProof

/-! # From the level comparisons to the whole restricted packet sum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet

universe u a b e q v p r g d w

private def linearTrace {H : Type} [Group H] [TopologicalSpace H] {m : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (π : TestAction.{w} m Q) : Q →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (π.act f)
  map_add' f g := by
    have h : π.act (f + g) = π.act f + π.act g := by
      let _ := m.measurable
      apply ContinuousLinearMap.ext
      intro x
      rw [add_apply, π.integrated, π.integrated, π.integrated,
        ← integral_add (π.integrable f x) (π.integrable g x)]
      simp only [Submodule.coe_add, Pi.add_apply, add_smul]
    rw [h, operatorTrace_add _ _ (π.traceClass f) (π.traceClass g)]
  map_smul' z f := by
    have h : π.act (z • f) = z • π.act f := by
      let _ := m.measurable
      apply ContinuousLinearMap.ext
      intro x
      rw [smul_apply, π.integrated, π.integrated]
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]
    rw [h, operatorTrace_smul _ _ (π.traceClass f)]
    rfl

private theorem sum_on_span {K : Type*} [AddCommGroup K] [Module ℂ K] {Idx : Type*}
    (L : Idx → K →ₗ[ℂ] ℂ) (M : K →ₗ[ℂ] ℂ) (W : Set K) (hW : Submodule.span ℂ W = ⊤)
    (h : ∀ f ∈ W, HasSum (fun i => L i f) (M f)) (f : K) :
    HasSum (fun i => L i f) (M f) := by
  have hf : f ∈ Submodule.span ℂ W := by rw [hW]; exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp only [map_zero]; exact hasSum_zero
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul z x _ hx => simp only [map_smul, smul_eq_mul]; exact hx.mul_left z

theorem packetComparison : PacketComparisonStatement.{u,a,b,e,q,v,p,r,g,d,w} := by
  intro hm he hs hhecke hproj hpartition hlevels hdiscrete hradius hjoint hord hsplit
    F _ _ X _ _ D Q q t c hnorm hchars hfull n smooth counted A _ _ _ _ _ _ κ H _ _ hOrd
    I R Y E B Y' hAt hExp hClass L _ Irr P U G _ _ loc ε C _ σ π J V k M ha hn hmul hstar
    W hW hw Occ
  have hcover := ((hpartition X D hnorm hchars hfull).2 q).cover t c
  have htc := D.operator_traceClass counted q t c
  obtain ⟨m, hmTrace, huniq⟩ := (hdiscrete hlevels X D q t c hcover htc).1
  let inc : X.D.symmetric σ →ₗ[ℂ] X.D.space :=
    Submodule.inclusion (show X.D.symmetric σ ≤ X.D.space from fun _ hf => hf.1)
  have hsums (f : X.D.symmetric σ) :
      HasSum (fun i : Occ => operatorTrace ((π i.2.val).act f)) (operatorTrace (M f)) := by
    change HasSum _ (operatorTrace (D.operator q t c (inc f)))
    rw [← (hmTrace (inc f)).2]
    refine sum_on_span (fun i : Occ => linearTrace (π i.2.val)) (m.comp inc) W hW ?_ f
    intro a haW
    obtain ⟨S, h, l, y, T, z, hl, hrad, hmatch, hu, hp, ht, hz, hid⟩ := hw a haW
    obtain ⟨m', ⟨hm', _, hcomp⟩, _⟩ :=
      (hsplit hradius hjoint hord hlevels hdiscrete X H S (D.level S h) t I R Y
        hrad hAt hExp q c).2 hOrd D rfl hcover htc
    have heq : m' = m := huniq m' hm'
    subst m'
    have hsum := (hcomp l).2.2.2.2.2.2 B Y' hClass y hmatch
    have heval := add_right_cancel (hsum.trans hid)
    have hlevel : includeLevel l = inc a := Subtype.ext hl
    change m (includeLevel l) = _ at heval
    rw [hlevel] at heval
    rw [LinearMap.comp_apply, heval]
    exact (hproj P U loc ε C T z (fun i => operatorTrace ((π i).act a)) hu hp ht hz).2
  refine ⟨hsums, hhecke hm he hs D q t c σ (fun i : Occ => π i.2.val) V k ha
    (fun i => hn i.2.val) ?_ ?_ (fun f => ⟨htc (inc f), hsums f⟩)⟩
  · intro f g
    obtain ⟨h, h₁, h₂⟩ := hmul f g
    exact ⟨h, h₁, fun i => h₂ i.2.val⟩
  · intro f
    obtain ⟨h, h₁, h₂⟩ := hstar f
    exact ⟨h, h₁, fun i => h₂ i.2.val⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
