import Langlands.Endoscopy.Classification.OrderedIncidence
import Langlands.Endoscopy.Classification.OrderedOrbitLift
import Langlands.Endoscopy.Classification.LocalPrincipalShifts

/-! # Ordered Levi point maps on measured representatives -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification
open Langlands.GroupScheme SimultaneousTransfer LocalGroup PrincipalCuts Packet
open scoped PointInstances
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a z

/-- Conjugacy of the included Levi point with the specified term in the acting group. -/
def LocalGroup.Cut.MatchesPoint {G : LocalGroup.{g}} {H : OpenSubgroup G.X}
    (C : Cut G H) (m : C.M) (y : G.X) : Prop :=
  ∀ v : H.toSubgroup, v.val = y → ConjugateIn (G.acted H) m.val v

namespace PacketTable.Orbital.Atlas.MeasuredRows
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    (M : A.MeasuredRows Y) {p : Y.P} {t : Y.rows.Weyl p}
    (L : LeviRows.{g,g,z} F (Y.leviOrbits p t))
    (I : M.datum.Line L.entry.m L.central L.tori)
    (b : Subgroup.center (Y.ambient.cut p).M)
    (d : Subgroup.center (Y.pos.cut (Y.rows.target p t).1).M)
    (e : Subgroup.center (Y.neg.cut (Y.rows.target p t).2).M)

/-- Compatibility of the actual charts, on every rational point and on one
central step. The group and Levi representatives can be chosen independently. -/
structure PointAlignment : Prop where
  source : ∀ y, (M.entry.point (I.source.chart.j y)).val * M.entry.rep =
    ((L.entry.point y).val * L.entry.rep).val.val
  target : ∀ y, productPoints D x s M.entry (I.target.up.chart.j y) =
    ((L.entry.pairPoint y).1.val.val, (L.entry.pairPoint y).2.val.val)
  sourceStep : (L.entry.point I.z).val = b.val
  targetStep : L.entry.pairPoint I.w = (d.val,e.val)

/-- Transport of the actual terms along any rational conjugators. No choice of
permutation or class representatives is built into the chart identities. -/
def PointAlignment.Transports : Prop :=
  ∀ (n : ℕ) (l : L.entry.m.N.rows L.entry.m.E) (m : M.datum.N.rows M.datum.E),
    let R := Y.leviOrbits p t
    let S := Y.groupOrbits
    let v := L.classes.row l
    let u := M.classes.row m
    (∀ i j, (∃ g, (rationalTwist M.datum.X.α).conj g
        (I.source.chart.j (I.z ^ n * (L.classes.source l i).val.val)) =
          (M.classes.source m j).val.val) →
      (Y.ambient.cut p).MatchesPoint
        (b.val ^ n * termPoint (L := (Y.ambient.cut p).leviGroup) (R.source v) i)
        ((S.source u).term j).x) ∧
    (∀ i j, (∃ g, (rationalTwist (Iso.refl M.datum.H)).conj g
        (I.target.up.chart.j
          (Mul.mul (α := rationalPoints L.entry.m.H) (I.w ^ n) (L.classes.target l i).val.val)) =
          (M.classes.target m j).val.val) →
      (Y.pos.cut (Y.rows.target p t).1).MatchesPoint
        (d.val ^ n * termPoint (L := (Y.pos.cut (Y.rows.target p t).1).leviGroup) (R.pos v) i.1)
        ((S.pos u).term j.1).x ∧
      (Y.neg.cut (Y.rows.target p t).2).MatchesPoint
        (e.val ^ n * termPoint (L := (Y.neg.cut (Y.rows.target p t).2).leviGroup) (R.neg v) i.2)
        ((S.neg u).term j.2).x)

/-- Central translation preserves the normalization, and the rational charts
transport conjugacy to the terms at every power, including zero. -/
def PointTransportStatement : Prop :=
  (∀ {G : LocalGroup.{g}} (X Y : Orbit G 1) (z : Subgroup.center G.X),
    Orbit.Shift z X Y → UnitCore X → UnitCore Y) ∧
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    (M : A.MeasuredRows Y) {p : Y.P} {t : Y.rows.Weyl p}
    (L : LeviRows.{g,g,z} F (Y.leviOrbits p t))
    (I : M.datum.Line L.entry.m L.central L.tori)
    (b : Subgroup.center (Y.ambient.cut p).M)
    (d : Subgroup.center (Y.pos.cut (Y.rows.target p t).1).M)
    (e : Subgroup.center (Y.neg.cut (Y.rows.target p t).2).M),
    M.PointAlignment L I b d e → PointAlignment.Transports M L I b d e

end PacketTable.Orbital.Atlas.MeasuredRows
end Langlands.Endoscopy.Classification
