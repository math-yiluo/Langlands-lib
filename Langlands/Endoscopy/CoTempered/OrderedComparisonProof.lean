import Langlands.Endoscopy.CoTempered.OrderedComparison

/-! # Assemble the bounded comparison on the two sides of the swap -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u t v k i g r o a l f b d₁ s z₃ j z₅

set_option maxHeartbeats 5200000 in
theorem orderedComparison : OrderedComparisonStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,s,z₃,j,z₅} := by
  intro cut exchange fibers lifts horb ho hm V _ _ L G hp ht hb act Λ S A U rows tw choices
    R F U' M I H
  have packet : R.PacketInput G := (cut L G G.degree le_rfl).1 hp
  have normalization {x : Key G.extension} (hx : x.G.degree ≤ G.degree)
      (p : (R.table G.extension).Presentation x)
      (h : Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅}
        F (R.ops G.extension) p)) :
      Nonempty (OrderedNormalization.Data.{u,t,v,k,i,g,r,o,a,l,f,b,d₁,z₅}
        F (R.ops G.extension) p) := by
    obtain ⟨J⟩ := h
    obtain ⟨N,_⟩ := lifts.2 horb ho hm R G packet hx F (R.ops G.extension) p J
    exact ⟨N⟩
  refine ⟨H.duality, ?_, ?_, H.terminal,
    fun x hx p => normalization hx.bound p (H.operators x hx p), ?_⟩
  · obtain ⟨σ, hσ, _, ex, _⟩ :=
      exchange F.M (StarBounded.coordinates G.degree rows.coordinates) rows.closed
    intro x hx co
    exact ⟨tw, choices x hx co, ⟨σ, ex, rows.component σ hσ x hx co⟩, H.cuts x hx co⟩
  · intro x hx temp
    exact (fibers.2 L G ht hb G.extension x hx temp (act x hx temp)).2 I
  · intro x hx p co X Y q ht h gl
    obtain ⟨cmp, hq⟩ := H.pairs x hx p co q ht h gl
    exact ⟨cmp, fun one => normalization (x := X.swap.original) hx.bound q (hq one)⟩

end Langlands.Endoscopy.CoTempered
