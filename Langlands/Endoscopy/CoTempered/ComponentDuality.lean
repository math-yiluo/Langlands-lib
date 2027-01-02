import Langlands.Endoscopy.CoTempered.ComponentStarRows
import Langlands.Endoscopy.CoTempered.TraceGamma

/-! # Self-dual residual parameters of a component standard row -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u g r i o t v k l

/-- The inducing Arthur parameter and the ordinary parameter of its
component standard row are both conjugate self-dual on the common field. -/
def ComponentDualityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    (Q : ComponentInducing X), Q.I.F.ResidualDual

end Langlands.Endoscopy.CoTempered
