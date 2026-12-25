import Langlands.Endoscopy.CoTempered.StarChosenSwap

/-! # Choosing the inducing and ambient Jacquet comparisons together -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe u g r i o w t v k a l s

set_option maxHeartbeats 2000000 in
theorem starChosenSwap : StarChosenSwapStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro weights ambient exchange swap rows V _ _ K B J Λ S R W _ ok c T I U X Y A F σ
    hX hY hp cat hi he hσX hσY ty tx ha hf emb keep hinj
  obtain ⟨b,hb,hb'⟩ := ambient weights c A F cat ha hf emb keep
  have fixed (j) : I.dual (b (c.blocks.label j)) = b (c.blocks.label j) := by
    rw [hb, F.fixed]
  have middle (j) (hj : ¬Even (B.C.arthurDim ((B.P c.pres.residual).block j))) :
      (Y.weights j).middle = {b (c.blocks.label j)} := by
    rw [hb, F.middle j hj]
  obtain ⟨E,_⟩ := exchange c.blocks T.L Y.swap σ (hp _) (hp _) (he _) hσY (hi _) ty
  obtain ⟨D,hI,hY',hU,hk,hg,hm⟩ :=
    swap c.blocks T.L Y U hY (hp _) (hp _) (hi _) E b fixed middle
  -- Only the indexing and the marked occurrence are needed from the swap.
  -- Supply the common basis again to make its action on the ambient labels explicit.
  obtain ⟨I',Z,U',assign,good,e,lab,gen,_,_,_⟩ := D
  change I' = I at hI
  subst I'
  change HEq Z Y at hY'
  have heq : Z = Y := eq_of_heq hY'
  subst Z
  change U' = U at hU
  subst U'
  let D : JacquetSwap.{u,g,r,i,o,w,t,v,k,s} c.blocks T.L :=
    ⟨I,Y,U,assign,good,e,lab,gen,b,fixed,middle⟩
  refine ⟨D,rfl,HEq.rfl,rfl,hk,hg,hm,?_⟩
  intro same
  let H : SwapTraceCatalog X.swap := ⟨σ,(he _).trace,(he _).good,hσX⟩
  have fixed' (j) : I.dual (b (c.ambientName j)) = b (c.ambientName j) := by
    rw [hb', A.fixed]
  have middle' (j) (hj : ¬Even (B.C.arthurDim ((B.P c.key).block j))) :
      (X.weights j).middle = {b (c.ambientName j)} := by
    rw [hb', A.middle j hj]
  obtain ⟨Z,hZ⟩ := rows.2.1 c T D same cat hp X hX (hi _) H tx fixed' middle' (hinj same)
  exact ⟨Z,heq_of_eq hZ⟩

end Langlands.Endoscopy.CoTempered
