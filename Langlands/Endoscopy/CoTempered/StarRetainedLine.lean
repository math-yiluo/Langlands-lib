import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # The distinguished GL line on a smaller presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l

/-- A standard row on any presentation retaining the distinguished block
has the original cuspidal label when the segment names are faithful. -/
def StarRetainedLineStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S), A.domain R c.mark →
    Function.Injective (fun δ => matrixConstituents (A.E.weil δ)) →
    ∀ {y : Key K} {q : B.Presentation y} {j : Fin q.t} {d : (B.packet q.residual).Occ}
      (X : StarStandardRow A.M A.E q j d), q.gl j = c.pres.gl c.T.j → X.ρ = c.mark.ρ

end Langlands.Endoscopy.CoTempered
