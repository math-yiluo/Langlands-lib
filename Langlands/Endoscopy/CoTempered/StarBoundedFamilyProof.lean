import Langlands.Endoscopy.CoTempered.StarBoundedFamily

/-! # Reindexing both sides of the Aubert assignment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StarBounded
open scoped Classical
universe g r i o t v k s

namespace StarBounded
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {N : ℕ}

/-- At a key within the bound, forgetting the bound on occurrences is an equivalence. -/
private def forgetBound (B : PacketTable.{t,v,k,i,g,r,o} K) {x : Key K} (h : x.G.degree ≤ N) :
    ((table B N).packet x).Occ ≃ (B.packet x).Occ where
  toFun j := j.val
  invFun j := ⟨j,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end StarBounded

/-- The restricted Aubert family satisfies the assignment, sign and virtual
character conditions exactly when the original family does. -/
theorem starBoundedFamily : StarBoundedFamilyStatement.{g,r,i,o,t,v,k,s} := by
  intro V _ _ K B N U
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro assigned x h c
    let X := U.source x h c
    let src := forgetBound B (x := X.swap.original) (N := N) h
    let dst := forgetBound B (x := x) h
    obtain ⟨f,hf,hp⟩ := assigned x h c
    exact ⟨(src.symm.trans f).trans dst,fun j => hf (src.symm j),fun j => hp (src.symm j)⟩
  · intro assigned x h c
    let X := U.source x h c
    let src := forgetBound B (x := X.swap.original) (N := N) h
    let dst := forgetBound B (x := x) h
    obtain ⟨f,hf,hp⟩ := assigned x h c
    exact ⟨(src.trans f).trans dst.symm,fun j => hf (src j),fun j => hp (src j)⟩
  · exact fun H x h c j => H x h c ⟨j,h⟩
  · exact fun H x h c j => H x h c j.val
  · exact fun H x h c z j => H x h c z ⟨j,h⟩
  · exact fun H x h c z j => H x h c z j.val

end Langlands.Endoscopy.CoTempered
