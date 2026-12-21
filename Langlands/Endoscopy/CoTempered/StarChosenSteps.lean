import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # Scalar induction using a single choice of Jacquet comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S}

/-- A choice shared by the initial and recursive arguments. The embedding
in the swap can be chosen with the ambient blocks in view. -/
structure StarChosenRow
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W ok) where
  P : c.X.Parabolics
  T : JacquetTable (L.table G.extension) W
  previous : T.Previous
  D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L
  inputs : StarBranchInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} L (G := G) c P T D

set_option maxHeartbeats 2000000 in
/-- The four branches only require one comparison on each completed
labeling. In particular an unused label need not be assigned an
arbitrary infinitesimal class before treating the ambient packet. -/
def StarChosenStepsStatement : Prop :=
  StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q} →
  StarShapeStatement.{u,g,max g r,i,o,w,t,v,k} → DirectSumLStatement.{u} →
  StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1} →
  StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)), L.PacketInput G →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    (∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))),
      Function.Surjective c.blocks.basis →
      Nonempty (StarChosenRow.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} L (G := G) c)) →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (L.ops G.extension) S W (starScope L G (A.domain (L.ops G.extension))))

end Langlands.Endoscopy.CoTempered
