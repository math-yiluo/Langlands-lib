import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # Completing the Weil labels on a Jacquet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q

set_option maxHeartbeats 1800000 in
/-- On a fixed field it suffices to construct Jacquet rows when the Weil
labels cover the full irreducible basis. -/
def StarRowBasisStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    (∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))),
      Function.Surjective c.blocks.basis →
      ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q}
        L (G := G) U c h co)) →
    ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))),
      ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q}
        L (G := G) U c h co)

end Langlands.Endoscopy.CoTempered
