import Langlands.Endoscopy.Classification.AubertMeasuredRows

/-! # The same measured rows at equal ordered embedding indices -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.Atlas
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet
open scoped PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a b
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {Q : Atlas F D}

namespace MeasuredRows

private def atGroups {j : OrderedIndex D} {P N : B.C.G} (hp : j.H = P) (hn : j.J = N)
    (C : Ordered F (B.Y.group j.G) (B.Y.group j.H) (B.Y.group j.J))
    (z : rationalPoints C.m.H) : (B.Y.group P).X × (B.Y.group N).X :=
  ((hp ▸ (C.product z).1.val : B.S.Point P), (hn ▸ (C.product z).2.val : B.S.Point N))

/-- Separate the ordered embedding index from the names of the factor keys.
The weights still use the row normalization at the three indexed groups. -/
private structure Indexed (Q : Atlas F D) (j : OrderedIndex D) {P N : B.C.G}
    (hp : j.H = P) (hn : j.J = N)
    (O : LocalGroup.OrderedOrbits (B.Y.group j.G) (B.Y.group P) (B.Y.group N)) where
  entry : Ordered F (B.Y.group j.G) (B.Y.group j.H) (B.Y.group j.J)
  lookup : Q.ordered j = some entry
  central : entry.m.S.CentralMeasures
  tori : entry.m.S.TorusMeasures
  classes : O.Classes ((entry.m.adjust (B.orderedUnit j.G j.H j.J)).localMatching central tori)
  source : classes.SourceOrbits (fun z => (entry.point z).val * entry.rep)
  diagonal : classes.ProductTarget (atGroups hp hn entry)
  mixed : O.ProductRows (entry.m.stableSpace central tori) (atGroups hp hn entry)

private def move {j k : OrderedIndex D} {P N A C : B.C.G}
    {hp : j.H = P} {hn : j.J = N} {ha : k.H = A} {hc : k.J = C}
    {O : LocalGroup.OrderedOrbits (B.Y.group j.G) (B.Y.group P) (B.Y.group N)}
    {R : LocalGroup.OrderedOrbits (B.Y.group k.G) (B.Y.group A) (B.Y.group C)}
    (e : j = k) (same : HEq O R) (M : Indexed Q k ha hc R) : Indexed Q j hp hn O := by
  subst k P N A C
  cases eq_of_heq same
  exact M

private theorem move_data {j k : OrderedIndex D} {P N A C : B.C.G}
    {hp : j.H = P} {hn : j.J = N} {ha : k.H = A} {hc : k.J = C}
    {O : LocalGroup.OrderedOrbits (B.Y.group j.G) (B.Y.group P) (B.Y.group N)}
    {R : LocalGroup.OrderedOrbits (B.Y.group k.G) (B.Y.group A) (B.Y.group C)}
    (e : j = k) (same : HEq O R) (M : Indexed Q k ha hc R) :
    let L := move (hp := hp) (hn := hn) (O := O) (R := R) e same M
    HEq L.entry M.entry ∧ HEq L.classes M.classes ∧ HEq L.classes.scale M.classes.scale := by
  subst k P N A C
  cases eq_of_heq same
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

variable {x y : Key K} {q : A (B.P x).I} {s : A (B.P y).I}
    {Y : Q.table.row.OrderedCuts x q} {Z : Q.table.row.OrderedCuts y s}

private def indexed (M : Q.MeasuredRows Z) :
    Indexed Q (orderedIndex D y s)
      (congrArg ECR.Parameter.group (D.choice y s).pos.eq.symm)
      (congrArg ECR.Parameter.group (D.choice y s).neg.eq.symm) Z.groupOrbits :=
  ⟨M.entry,M.lookup,M.central,M.tori,M.classes,M.source,M.diagonal,M.mixed⟩

/-- Reuse all measured group rows, including the mixed grid, across a
change of packet keys with the same embedding and ordered orbit data. -/
def reindex (M : Q.MeasuredRows Z) (e : orderedIndex D x q = orderedIndex D y s)
    (same : HEq Y.groupOrbits Z.groupOrbits) : Q.MeasuredRows Y :=
  let R := move (ha := congrArg ECR.Parameter.group (D.choice y s).pos.eq.symm)
    (hc := congrArg ECR.Parameter.group (D.choice y s).neg.eq.symm)
    (hp := congrArg ECR.Parameter.group (D.choice x q).pos.eq.symm)
    (hn := congrArg ECR.Parameter.group (D.choice x q).neg.eq.symm)
    (O := Y.groupOrbits) (R := Z.groupOrbits) e same M.indexed
  ⟨R.entry,R.lookup,R.central,R.tori,R.classes,R.source,R.diagonal,R.mixed⟩

theorem reindex_data (M : Q.MeasuredRows Z) (e : orderedIndex D x q = orderedIndex D y s)
    (same : HEq Y.groupOrbits Z.groupOrbits) :
    let L := M.reindex (Y := Y) e same
    HEq L.entry M.entry ∧ HEq L.classes M.classes ∧ HEq L.classes.scale M.classes.scale :=
  move_data (Q := Q) (j := orderedIndex D x q) (k := orderedIndex D y s)
    (ha := congrArg ECR.Parameter.group (D.choice y s).pos.eq.symm)
    (hc := congrArg ECR.Parameter.group (D.choice y s).neg.eq.symm)
    (hp := congrArg ECR.Parameter.group (D.choice x q).pos.eq.symm)
    (hn := congrArg ECR.Parameter.group (D.choice x q).neg.eq.symm)
    (O := Y.groupOrbits) (R := Z.groupOrbits) e same M.indexed

end MeasuredRows
end Langlands.Endoscopy.Classification.PacketTable.Orbital.Atlas
