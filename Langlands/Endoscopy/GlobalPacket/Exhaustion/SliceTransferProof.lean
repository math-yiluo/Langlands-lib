import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTransfer
import Langlands.Stabilization.Global.HeckeSplitProof

/-! # Passing from smooth character transfer to operator traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter Topology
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
open Langlands.HarmonicAnalysis
universe a b e v p r g d w m n
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

theorem sliceTransfer : SliceTransferStatement.{a,b,e,v,p,r,g,d,w,m,n} := by
  intro hs hb F _ _ X _ _ D Q q t c A _ _ _ _ _ κ H _ _ E B Y σ O S₀ L P N T hc hcomp hslice j x hx
  obtain ⟨u,hu⟩ := (hs hc S₀ (fun _ => Measure.haar) (fun _ _ => inferInstance)).2 N σ T j x hx
  let f := sliceFactors X σ (T.S j) u (T.v j)
  rcases hslice j with ⟨he,R,hR⟩ | ⟨hempty,single,W₀,_,G,_,L₀,ψ,p₀,R,hs',ha,hσ,U,k,hd,hr,hpr⟩
  · obtain ⟨_,V,W,_,h⟩ := hb D σ N (T.d j)
    obtain ⟨hreg,_,hinv⟩ := h _ _ f (T.separated j x hx).1 (T.bound j x) hu
    have finite (p : FinitePlace F) (hp : p ∈ T.S j) :
        ∃ z : SchwartzBruhat (PlaceGroupPoints F X.G (.inr p)), z.val = (T.v j p).val := by
      have hm : Sum.inr p ∈ slicePlaces (T.S j) := by simp [slicePlaces,hp]
      refine ⟨⟨f (.inr p),?_,(hreg _ hm).2⟩,?_⟩
      · rw [IsLocallyConstant.iff_eventually_eq]
        intro a
        have hv : ∀ᶠ b in 𝓝 a, b * a⁻¹ ∈ W p :=
          (continuous_id.mul continuous_const).continuousAt ((W p).isOpen.mem_nhds (by simp))
        filter_upwards [hv] with b hba
        simpa only [mul_assoc,inv_mul_cancel,mul_one] using hinv p hm (b * a⁻¹) hba a
      · simp only [f,sliceFactors,ite_eq_left hp]
    choose z hz using finite
    obtain ⟨y,hy,⟨hval⟩⟩ := hR x hx u hu z hz
    refine ⟨y,u,hy,hu,?_⟩
    have hzero : Selected.proper D q t c H (T.admissible j) (T.level j x) = 0 :=
      H.remainder_eq_zero _ _ he _
    rw [hval.weighted_eq,hzero,add_zero]
    apply congrArg (projectedTrace O.C O.ε)
    funext s
    refine Finset.prod_congr rfl fun v hv => Finset.sum_congr rfl fun i _ => ?_
    apply congrArg (_ * ·)
    rcases v with v | p
    · simp only [LocalModels.values,AdmissibleFactors.op,sliceFactors]
      exact congrArg (fun R : LocalAction.{w} (PlaceGroupPoints F X.G (.inl v)) =>
        operatorTrace (R.act (N.localMeasure (.inl v)) (u v).val)) (hcomp.1 v i).symm
    · have hp : p ∈ T.S j := by simpa using hv
      obtain ⟨_,_,_,_,_,htr⟩ := hcomp.2 p i
      have htr' := htr (N.localMeasure (.inr p)) (z p hp)
      simp only [LocalModels.values,dite_eq_left hp,AdmissibleFactors.op,sliceFactors,ite_eq_left hp,← htr']
      rw [hz p hp]
  · obtain ⟨y,hy,hp⟩ := hpr x hx
    refine ⟨y,u,hy,hu,?_⟩
    rw [hp.cancel single hd hr,projectedTrace,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,zero_add]

end Langlands.Endoscopy.GlobalPacket.Exhaustion
