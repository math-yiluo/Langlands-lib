import Langlands.Endoscopy.Classification.AubertOrderedAtlas
import Langlands.Endoscopy.Classification.AubertProductOrbits
import Langlands.Endoscopy.Classification.OrderedImage

/-! # Ordered packet charts from measured orbit maps -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace Side
variable {M : Multiset B.C.Block} (d : B.Side x M)

def atPoint (z : B.S.Point d.factor.param.group) : (B.group d.key).X :=
  ((congrArg ECR.Parameter.group d.eq.symm) ▸ z : B.S.Point (B.P d.key).group)

theorem atKey_atPoint (t : B.S.ConnectedTest d.factor.param.group)
    (z : B.S.Point d.factor.param.group) :
    (d.atKey rfl t).val (d.atPoint z) = t.val z := by
  have aux {G H : B.C.G} (e : G = H) (t : B.S.ConnectedTest G) (y : B.S.Point G) :
      (e ▸ t : B.S.ConnectedTest H).val (e ▸ y : B.S.Point H) = t.val y := by
    subst H
    rfl
  exact aux (congrArg ECR.Parameter.group d.eq.symm) t z

end Side

namespace Orbital.Atlas
open Transfers.OrderedCuts
variable (U : Atlas F D)
    (C : Ordered F (B.group x) (B.Y.group (D.choice x s).pos.factor.param.group)
      (B.Y.group (D.choice x s).neg.factor.param.group))

/-- Pull the two connected coordinates into the groups at the chosen packet keys. -/
def productPoints (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)
    (C : Ordered F (B.group x) (B.Y.group (D.choice x s).pos.factor.param.group)
      (B.Y.group (D.choice x s).neg.factor.param.group))
    (z : rationalPoints C.m.H) :
    (B.group (D.choice x s).pos.key).X × (B.group (D.choice x s).neg.key).X :=
  ((D.choice x s).pos.atPoint (C.product z).1.val, (D.choice x s).neg.atPoint (C.product z).2.val)

theorem target_apply (t : (U.table.row.E x s).Tests) (z : rationalPoints C.m.H) :
    (U.target C t).val z =
      left (D := U.table.row) (x := x) (s := s) t (productPoints D x s C z).1 *
      right (D := U.table.row) (x := x) (s := s) t (productPoints D x s C z).2 := by
  exact (congrArg₂ (· * ·) ((D.choice x s).pos.atKey_atPoint t.1 (C.product z).1.val)
    ((D.choice x s).neg.atKey_atPoint t.2 (C.product z).2.val)).symm

/-- Geometric data for one component of the ordered packet transfer. -/
structure MeasuredRows (Y : U.table.row.OrderedCuts x s) where
  entry : Ordered F (B.group x) (B.Y.group (D.choice x s).pos.factor.param.group)
    (B.Y.group (D.choice x s).neg.factor.param.group)
  lookup : U.ordered (orderedIndex D x s) = some entry
  central : entry.m.S.CentralMeasures
  tori : entry.m.S.TorusMeasures
  classes : Y.groupOrbits.Classes ((rowDatum (D := D) x s entry).localMatching central tori)
  source : classes.SourceOrbits (fun z => (entry.point z).val * entry.rep)
  diagonal : classes.ProductTarget (productPoints D x s entry)
  mixed : Y.groupOrbits.ProductRows (entry.m.stableSpace central tori) (productPoints D x s entry)

namespace MeasuredRows
variable {U} {Y : U.table.row.OrderedCuts x s} (R : U.MeasuredRows Y)

def chart : Y.GroupChart ((rowDatum (D := D) x s R.entry).localMatching R.central R.tori) :=
  U.groupChart R.entry R.lookup Y R.central R.tori R.classes
    (fun f _ => R.classes.sourceTest_of_orbits R.source R.entry.m.trivial (R.entry.source_apply f))
    (fun t => R.classes.targetTest_of_product R.diagonal (U.target_apply R.entry t))

theorem evaluations (i j : Y.groupOrbits.Regular) :
    ∃ (p : Regular (R.entry.m.stableSpace R.central R.tori).φ) (a : ℂ), ∀ t,
      Y.grid (pair t) i j = a * (R.entry.m.stableSpace R.central R.tori).tests.orbital p
        (R.chart.target t) := by
  obtain ⟨p,a,h⟩ := R.mixed.mixed i j
  refine ⟨p,a,fun t => ?_⟩
  exact h (left t) (right t) (U.target R.entry t) (U.target_apply R.entry t)

include R in
theorem charts :
    ∃ (X : SourceSpace F) (V : StableSpace F) (q : LocalMatching X V)
      (C : Y.GroupChart q), ∀ i j, ∃ (p : Regular V.φ) (a : ℂ), ∀ t,
        Y.grid (pair t) i j = a * V.tests.orbital p (C.target t) :=
  ⟨_,_,_,R.chart,R.evaluations⟩

end MeasuredRows
end Orbital.Atlas
end Langlands.Endoscopy.Classification.PacketTable
