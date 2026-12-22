import Langlands.Endoscopy.Tempered.GlobalizedWeakStatement
import Langlands.Endoscopy.Tempered.TransportedActionProof
import Langlands.Endoscopy.Tempered.StandardRowProof
import Langlands.Endoscopy.Tempered.WeakGlobalizationProof
import Langlands.Endoscopy.Tempered.RealLeviExpansionProof
import Langlands.Endoscopy.Tempered.LocalizedWeakProof

/-! # Isolating the component of the globalized row -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis

universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η

private theorem covers_reindex {ι : Type I} [Fintype ι] {Z : Signs ι} {M : Z.Presentation.{I,S}}
    {V : Type v} [Fintype V] {W : Type w} [Fintype W] (τ : V ≃ W)
    {π : W → Signs.RealPacket.{I,S,L,J} M} (h : Signs.Covers π) :
    Signs.Covers (fun v => π (τ v)) := by
  intro χ
  obtain ⟨m, hm⟩ := h χ
  exact ⟨fun v => m (τ v), (Fintype.sum_equiv τ _ _ (fun _ => rfl)).trans hm⟩

theorem globalizedWeak : GlobalizedWeakStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η} := by
  intro P hpres hlift hd ι _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord A M Q cse _ hpat hplus
    href N F D C hD hsum Treal τ Rreal ψ hlocal
  obtain ⟨ht,heven,_,J₀,a₀,htag,hx₀,ha₀⟩ := standardRow P hpres L₀ R₀ Q cse hpat hplus href
  obtain ⟨ha,hf,htests,hcomp⟩ := weakGlobalization.{I,K,B,u,O,x,S,U,S,L,J} L₀ P₀ A₀ Hf T₀
  have hs := hsum ha hf ((htests hseed).2 hrules hcoord)
  obtain ⟨_,_,hc,hcov,_⟩ := hcomp A M Q M
  let T := RealInduction.traces Rreal
  have hY : ∀ v, Nonempty (T.Y v) := fun v => ⟨(0 : (Rreal v).D.allowed)⟩
  have hind : ∀ v, LinearIndependent ℂ (T.trace v) := by
    intro v
    exact (realLeviSeparation (Rreal v).S (Rreal v).regular).2 (Rreal v).fibres (Rreal v).weight
      (fun i => ((Rreal v).pairing i |>.val_isUnit (Rreal v).origin).ne_zero)
      (fun i => congrArg (fun χ => χ (Rreal v).origin) ((Rreal v).invariant i))
  have hw := localizedWeak.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,_,max o r,max o r,U,S}
    P hpres ht hlift hd A M Q M cse (hc cse hpat) heven J₀ a₀ hx₀ ha₀ D C hD hs _
    (covers_reindex τ (hcov Treal)) T ψ hind
  suffices h : ∃ i : Signs.X A cse,
      C.read (D.distinguished.loc.component (N.component i)) = Q.project a₀ ∧
      P.WeakWith (D.distinguished.pair i) by
    obtain ⟨i,hi,hh⟩ := h
    exact ⟨J₀,a₀,i,htag,ha₀,hi,hh⟩
  apply hw
  intro i _loc hN hS
  obtain ⟨⟨φ,⟨e,hμ,hm,he⟩,ψ₀,hval,hmatch⟩,haux,hreal⟩ := hlocal J₀ htag i hN hS
  refine ⟨((transportedAction P).2 D.distinguished i e hμ hm φ he).2 ψ₀ hval hmatch, ?_, ?_⟩
  · intro v
    obtain ⟨Q',hq,φ',e',hμ',hm',he'⟩ := haux v
    exact ⟨Q',hq,φ',((transportedAction Q').2 (D.aux v) i e' hμ' hm' φ' he').1⟩
  · intro j₀ hj hij e he hsub
    exact (realLeviExpansion Rreal e.toEmbedding D.arch ψ (hreal j₀ hj hij e he hsub)).2.2

end Langlands.Endoscopy.Tempered
