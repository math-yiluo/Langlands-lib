import Langlands.Endoscopy.CoTempered.StarComponentInputs
import Langlands.Endoscopy.CoTempered.StarBoundedInputsProof

/-! # The component theorem under a degree restriction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u v w i g r o a

namespace StarBounded
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {N : ℕ} {x : Key K}

/-- Component temperedness of the support, bijectivity onto it and descent of the
pairing pass to the occurrences of degree at most `N`. -/
private theorem component (_hx : x.G.degree ≤ N) (h : B.ComponentTemperedSubset x) :
    (table B N).ComponentTemperedSubset x := by
  obtain ⟨ht, hb, χ, hχ⟩ := h
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rintro c ⟨j,hj⟩
    exact ht c ⟨j.val,hj⟩
  · intro j k he
    have hv := congrArg Subtype.val he
    exact Subtype.ext (hb.1 (a₁ := j.val) (a₂ := k.val) (Subtype.ext hv))
  · rintro ⟨c,j,hj⟩
    exact ⟨j,Subtype.ext hj⟩
  · refine ⟨fun c => χ ⟨c.val, ?_⟩, fun j => hχ j.val⟩
    obtain ⟨j,hj⟩ := c.property
    exact ⟨j.val,hj⟩

end StarBounded

theorem starComponentInputs : StarComponentInputsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L G N hG
  refine ⟨(starBoundedInputs L G N hG).1, ?_⟩
  intro h H hH φ ht
  obtain ⟨hc,hb⟩ := h H hH φ ht
  exact ⟨StarBounded.character L (hH.trans hG) hc,
    StarBounded.component (x := H.key φ) (hH.trans hG) hb⟩

end Langlands.Endoscopy.CoTempered
