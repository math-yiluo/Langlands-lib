import Langlands.Endoscopy.CoTempered.StarSummand

/-! # The action on the smaller mixed diagram -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u g r i o t v k a

/-- The mixed local intertwining relation on the presentation gives the
required action on the marked inclusion of the binary diagram in §7.6.
Only the component identification of `StarSummandStatement` is used. -/
def StarMixedActionStatement : Prop :=
  OneBlockStatement.{t,v,k,i,g,r,o,a} → StarSummandStatement.{u,g,r,i,o,t,v,k,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (y : N.Occ) {X : StarData.{u,g,r,i,o}} (T : StarKeyData X B p) (M : StarMaps X),
    StarAt R p N y T M → R.Acts p N → M.Acts

end Langlands.Endoscopy.CoTempered
