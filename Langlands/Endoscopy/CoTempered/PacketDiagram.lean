import Langlands.Endoscopy.CoTempered.PacketMarked

/-! # The classical diagram in the compact series of the marked packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification PacketSeries

universe u g r i o t v k a l z j w m n

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3500000 in
/-- At the given packet mark, with the bottom arrow fixed before
specialization, the maximal value is bijective and the two composites
on the selected column have the scalar prescribed by the gamma ratio. -/
def PacketDiagramStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {T : StarKeyData X (L.table G.extension) p}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
    (M : StarMarked (L.ops G.extension) S T N y) (paired : X.I.act.IntertwiningMap X.I.act)
    (A : MarkedInput.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired),
    L.PacketInput G → HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
      (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap →
    PacketCoordinates.Normalized (L.ops G.extension) p →
    ((L.table G.extension).packet p.residual).MultiplicityFree →
    Function.Bijective (A.Z.F 0) ∧
    ∃ b : Binary (T := T) paired A.Z.M,
      let E := A.Z.refined b
      E.maps.Specialization ∧ (E.maps.Acts ↔ X.Equation) ∧ (X.Equation → StarTest E.maps) ∧
      ClassicalConclusion E.maps A.Z.images.diagram.compact.charts A.Z.images.bottom E.identification

end Langlands.Endoscopy.CoTempered.MainDiagram
