import Langlands.Endoscopy.CoTempered.ComponentStarRows

/-! # Image of a nonzero map from the selected standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u g r i o t v k a l
set_option maxHeartbeats 5000000

/-- Nonvanishing suffices to identify the image in the actual one-block
induction, using the head of the selected standard module and a splitting. -/
def ComponentSelectedImageStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s),
    (B.packet x).MultiplicityFree → R.Splitting p N →
    ∀ f : (Y.L.ind ((B.packet Y.z).label Y.c)).IntertwiningMap
      ((R.blockModel p Q.I.one Q.I.j).ind
        (R.blockRep p Q.I.j ((B.packet p.residual).toSupport d))),
      (∃ v, f v ≠ 0) → Set.range f = Set.range Y.incl

end Langlands.Endoscopy.CoTempered
