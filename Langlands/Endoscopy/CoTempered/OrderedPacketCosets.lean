import Langlands.Endoscopy.CoTempered.OrderedCosets
import Langlands.Endoscopy.CoTempered.OrderedPacketDual

/-! # The two single-coset tests in opposite packet positions -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open OrderedConnected OrderedPositions OrderedPacketPositions
universe t v k i g r o a

namespace OrderedPositions.Position

set_option maxHeartbeats 7600000
set_option backward.isDefEq.respectTransparency.types false

variable {F G H L M : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
    {E : RationalRealization F G} {e : G ≃ₜ* H}
    {A : ParabolicModel H M} {B : ParabolicModel G L} (D : Position E e A B)
    (Y : FinRep.{g,r} M) (τ : FinRep.{g,r} L) {w : A.Lift} {w' : B.Lift}
    (T : ParabolicModel.Operator Y.obj.representation w)
    (U : ParabolicModel.Operator τ.obj.representation w')

/-- Transport the Levi identification to the two translated coefficients
using the extension maps of the given operators. -/
def translatedIso (v : (D.P.realizeLevi D.m).aubertAction.obj (pull D.k Y) ≅ τ) :
    (D.P.realizeLevi D.m).aubertAction.obj (pull D.k (pull w.act.symm Y)) ≅ pull w'.act.symm τ :=
  let l : pull D.k (pull w.act.symm Y) ≅ pull D.k Y :=
    ObjectProperty.isoMk _ ((SmoothRep.pullbackFunctor D.k).mapIso (OrderedSections.extension Y.obj T))
  let r : pull w'.act.symm τ ≅ τ := ObjectProperty.isoMk _ (OrderedSections.extension τ.obj U)
  (D.P.realizeLevi D.m).aubertAction.mapIso l ≪≫ v ≪≫ r.symm

/-- Compare two maps on the actual opposite induction. Charts have been
removed at both ends before applying the Aubert functor. -/
def CosetTest (h : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  ∀ (s : OrderedSections.Comparison.{g,max (g+1) r} D.source)
    (t : OrderedSections.Comparison.{g,max (g+1) r} D.target)
    (v : (D.P.realizeLevi D.m).aubertAction.obj (pull D.k Y) ≅ τ),
    let X := pull D.k (pull w.act.symm Y)
    let Z := pull w'.act.symm τ
    let I := D.P.realizedInductionAction.{g,r} D.m
    let J := D.P.realizedOppositeInductionAction.{g,r} D.m
    let N := D.P.realizedOppositeInductionIso D.m h
    let P : I.obj (pull D.k Y) ⟶ I.obj X :=
      ObjectProperty.homMk ((D.b Y s).inv ≫ D.original Y T s)
    let d := N.app (pull D.k Y) ≪≫ J.mapIso v
    let d' := N.app X ≪≫ J.mapIso (D.translatedIso Y τ T U v)
    OrderedCosets.Pair D.P (pull D.m τ).obj (pull D.m Z).obj
      (X := (J.obj τ).obj) (Y := (J.obj Z).obj)
      (Representation.Equiv.refl _) (Representation.Equiv.refl _)
      (dualMap E.aubertAction d d' P).hom ((D.μ τ t).inv ≫ D.opposite τ U t)

end OrderedPositions.Position

set_option maxHeartbeats 8600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A nonzero Levi comparison and the two tests at the identity give the
flat deformation for the packet operators before extension. -/
def OrderedPacketCosetsStatement : Prop :=
  OrderedPacketDualStatement.{t,v,k,i,g,r,o,a} → OrderedSectionsStatement.{g,max (g+1) r} →
  OrderedTwistsStatement.{g,r} → OrderedOppositeFlatStatement.{g,r} →
  OrderedTorusStatement.{g,r} → OrderedCosetsStatement.{g,r} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} {x x' : Key K}
    (p : B.Presentation x) (q : B.Presentation x') (R : T.Operators)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] {E : RationalRealization F (B.group x).X}
    {e : (B.group x).X ≃ₜ* (B.group x').X}
    (D : Position E e (R.model q) (R.model p))
    (h : RationalAubertOppositeInductionStatement.{g,r}) (y : q.Class) (c : p.Class),
    let Y := coefficient R q y
    let τ := coefficient R p c
    OrderedPacketDual.Detects (D.P.realizeLevi D.m) (pull D.k Y) τ →
    D.CosetTest Y τ (w := R.lift q q.flipAll.toWeyl) (w' := R.lift p p.flipAll.toWeyl)
      (R.op q q.flipAll y) (R.op p p.flipAll c) h →
    D.FlatTest Y τ (w := R.lift q q.flipAll.toWeyl) (w' := R.lift p p.flipAll.toWeyl)
      (R.op q q.flipAll y) (R.op p p.flipAll c) h

end Langlands.Endoscopy.CoTempered
