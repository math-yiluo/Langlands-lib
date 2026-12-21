import Langlands.Endoscopy.CoTempered.StarAubertWeights
import Langlands.Endoscopy.CoTempered.JacquetAmbient

/-! # One labeling for the inducing and ambient weight strings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u g r i o w t v k a l s

/-- The GL label may be absent from the inducing parameter. Both copies
inserted at good parity must still receive the same infinitesimal class. -/
def StarAmbientWeightsStatement : Prop :=
  StarAubertWeightsStatement.{u,g,r,i,o,w,t,v,k,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {W : Type w}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {I : InfinitesimalData.{t,v,k,s} B.C}
    {X : B.AubertRow I c.key} {Y : B.AubertRow I c.pres.residual}
    (A : X.Bases) (D : Y.Bases), BlockTraceCatalog B →
    StarReadsBases A → StarReadsBases D → Nonempty (W ↪ I.Class) →
    (∀ j, A.base (c.pres.keep j) = D.base j) →
    ∃ b : W ↪ I.Class, (∀ j, b (c.blocks.label j) = D.base j) ∧
      ∀ j, b (c.ambientName j) = A.base j

end Langlands.Endoscopy.CoTempered
