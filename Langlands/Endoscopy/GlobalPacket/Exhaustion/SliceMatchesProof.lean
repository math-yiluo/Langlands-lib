import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceMatches

/-! # Matching on the Hecke module from the slice comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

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
universe a b e v p r g d w


theorem sliceMatches : SliceMatchesStatement.{a,b,e,v,p,r,g,d,w} := by
  intro hprod hfac hop hact hr hb htr hj hpv hpf hpt hjs hsa hl hk hsk hat hpart hd
    hfr hhj ho hsplit F _ _ X _ _ D Q q t c frame hch hfull n smooth count
    A _ _ _ _ _ _ κ H _ _ hord I R Y E B Y' hex hex' hcl had σ O hc hσ S₀ P N T
    hreal hrad hid hun hpair
  choose M trace ht using hop hact hr hb htr D P N T
  let z := fun j (p : FinitePlace F) (a : (O.P (.inr p)).Occ) =>
    operatorTrace (P.op N (.inr p) a (T.v j p).val)
  have outside (j) (p : FinitePlace F) (h : Sum.inr p ∉ slicePlaces (T.S j)) : p ∉ S₀ := by
    have hp : p ∉ T.S j := by simpa [slicePlaces] using h
    exact fun h₀ => hp (T.large j h₀)
  refine hj hpv hpf hpt hjs hsa hl hk hsk hat hpart hd hfr hhj ho hsplit D q t c
    frame.common hch hfull count H hord I R Y B Y' hex hex' hcl had σ O hc hσ
    T.V T.S T.admissible T.test T.level z trace T.W T.same ?_ hrad ?_ ?_
    (fun j => hprod hfac hc O P N T hreal j (M j) (trace j) (ht j)) ?_ ?_
  · apply top_unique
    rw [← T.span]
    apply Submodule.span_mono
    rintro _ ⟨j,x,rfl⟩
    exact ⟨j,x,(T.dense j) x,rfl⟩
  · intro j
    refine Selected.RankBound.ofFrame D q t c frame (T.d j) _ ?_ 1 ?_
    · intro x
      change X.D.HasBound (T.d j) (T.level j x).val
      rw [T.same]
      exact T.bound j x
    · intro x
      change (∫ g, ‖(T.level j x).val g‖ ∂Measure.haar) ≤ 1 * ‖x‖
      rw [T.same,T.norm,one_mul]
  · intro j x hx
    obtain ⟨y,u,hy,hu,he⟩ := hid j x hx
    let f := sliceFactors X σ (T.S j) u (T.v j)
    refine ⟨y,fun v i => operatorTrace (P.op N v i (f v)),hy,?_,?_,he⟩
    · exact ((ht j).2 x hx u hu).2.2.2.2
    · intro p hp
      simp only [z,f,sliceFactors,ite_eq_left hp]
  · rintro j (i | p) h
    · simp at h
    · exact hun p (outside j p h)
  · rintro j (i | p) h
    · simp at h
    · exact hpair p (outside j p h)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
