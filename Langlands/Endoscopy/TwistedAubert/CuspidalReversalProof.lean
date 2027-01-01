import Langlands.Endoscopy.TwistedAubert.CuspidalNormalizationProof
import Langlands.Endoscopy.TwistedAubert.SymmetricPullback
import Langlands.Endoscopy.TwistedAubert.CuspidalOpenCellProof
import Langlands.Endoscopy.TwistedAubert.CuspidalSpanningProof
import Langlands.Endoscopy.TwistedAubert.IncomingCut

/-! # Whittaker-normalized comparison on the terminal quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Aubert.ActualCutComplex
universe u v w

set_option maxHeartbeats 1200000

theorem cuspidalReversal : CuspidalReversalStatement.{u,v,w} := by
  intro p _ E K _ _ σ hσ n a hn _ha W hr hp hc ψ hψ
  let D := E.canonicalTopologicalData
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  have hB : W.shape.reverse = W.shape :=
    BlockShape.ext_of_size (B₁ := W.shape.reverse) (B₂ := W.shape) rfl (fun i => hr i.rev i)
  have hC : W.reverse.shape.reverse = W.reverse.shape :=
    congrArg BlockShape.reverse hB
  have hm := (glChain.{w,u,max u v}.2 p E D K σ hσ n hc).2.1
  obtain ⟨A,hA,hW,hR⟩ := cuspidalNormalization.{u,v,w} σ hσ hn W hr hp ψ hψ
  obtain ⟨S,hs,hS⟩ := hm.lift_induced W.shape hB W.tensor A hA
  have hSev (f) : W.ev (S f) = A (W.ev f) := by
    have h := hS f 1
    rw [map_one] at h
    exact h
  have hA' := twist_reverse_tensor σ hσ hB (fun i => (W.blocks i).representation) A hA
  obtain ⟨T,ht,hT⟩ := hm.lift_induced W.reverse.shape hC W.reverse.tensor
    (reverseAction (V := fun i => (W.blocks i : Type (max u v))) A) hA'
  have hTev (f) : W.reverse.ev (T f) = W.reverseTensor (A (W.reverseTensor.symm (W.reverse.ev f))) := by
    have h := hT f 1
    rw [map_one] at h
    exact h
  have hI := W.induced_finite hn
  refine ⟨hI,S,hs,T,ht,hW S hs hSev,hR T ht hTev,?_⟩
  let Z := GLComplex.pinned.{w,u,v} D σ hσ n hc W.induced hI S hs
  obtain ⟨j,hj,hrange⟩ := cuspidalOpenCell σ hσ hn W hB hc hI A hA S hs hSev T ht hTev
  have hsup : Z.Supported W.shape :=
    (W.isInduced hn (Z := Z) (Representation.Equiv.refl _)).supported
  have hrep := cuspidalSpanning σ hσ hn W hr hB hc hI S hs (Z.other_term_subsingleton hn hr hsup)
  have hq : Function.Surjective ((Z.projection (a+a-1)).comp ((Z.insertTerm W.shape).comp j)) := by
    intro y
    obtain ⟨f,rfl⟩ := Z.termProjection_surjective_of_uniform hn hr hsup y
    obtain ⟨f₀,h₀,heq⟩ := hrep f
    obtain ⟨v,rfl⟩ := hrange f₀ h₀
    exact ⟨v,heq.symm⟩
  obtain ⟨e,he⟩ := Z.compare_reversed hn W hB (Representation.Equiv.refl _) T j hj hq
  refine ⟨e,fun x => ?_⟩
  have he' := he x
  rw [show (a+a)/2 = a by omega] at he'
  exact he'

end Langlands.Endoscopy.TwistedAubert
