import Langlands.Endoscopy.CoTempered.StarPowerRow

/-! # Choosing labels before the Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates StarBounded
open scoped Classical
universe u g r i o w t v k a l s

set_option maxHeartbeats 3000000 in
theorem starPowerRow : StarPowerRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro lem V _ _ L G ht bij spec Λ S A U H W _ names R F c surj
  have hgood := (lem.spectral L G G.extension ht spec).2
  have paired : StarTablePairings R G := by
    intro J hj ψ temp
    obtain ⟨hi,hs⟩ := bij J hj ψ temp
    refine ⟨fun _ _ h => Subtype.ext (hi h),fun χ => ?_⟩
    obtain ⟨j,hj'⟩ := hs χ
    exact ⟨⟨j,hj⟩,hj'⟩
  let U' := family U
  have assigned : U'.Assigned := (lem.family U).1.mpr H.assigned
  obtain ⟨⟨X,_⟩,inj⟩ := lem.bases (labels H.labels)
  obtain ⟨M,Z,cat,temp,marked,ordinary,swaps⟩ := lem.swap lem.comparisons R G paired U'
    assigned X (coordinates G.degree H.coordinates) F H.closed H.component (inj H.full W names) c surj
  let Y : StarRowLabels (L := R) (G := G) (A := F) c :=
    ⟨M,Z,cat,fun x => (temp x).1,fun x => (temp x).2,marked,ordinary⟩
  refine ⟨Y,?_⟩
  intro T hM prev
  obtain ⟨co,D,hI,hA,hJ,hG,hπ,hb⟩ := swaps T hM
  let perm : Equiv.Perm (TableIrr (R.table G.extension)) :=
    (Equiv.sigmaCongrRight fun J => Equiv.ofBijective (U'.J.dual J)
      ⟨U'.J.injective J,H.onto J⟩).symm
  have act : JacquetHead.Action D.dual perm := by
    rw [hJ]
    exact fun _ _ => rfl
  exact ⟨⟨T,hM,prev,hgood,co,D,hI,hA,hJ,perm,act,hG,hπ,hb⟩,rfl⟩

end Langlands.Endoscopy.CoTempered
