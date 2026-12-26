import Langlands.Endoscopy.CoTempered.OrderedPacketPositions

/-! # Detecting the signed Levi relation in opposite packet positions -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open OrderedConnected OrderedPositions OrderedPacketPositions
universe t v k i g r o a

namespace OrderedPacketDual

/-- A nonzero map from the rational Aubert image to the proposed coefficient. -/
def Detects {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    (E : RationalRealization F G) (A B : FinRep.{g,r} G) : Prop :=
  ∃ f : (E.aubertFunctor.{g,r}.obj A.obj).representation.IntertwiningMap B.obj.representation,
    f ≠ 0

end OrderedPacketDual

open OrderedPacketDual
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- For one block the analytic comparison itself supplies the signed class relation.
At other lengths the remaining test is detection by a single nonzero map. -/
def OrderedPacketDualStatement : Prop :=
  (∀ {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    (E : RationalRealization F G) (A B : FinRep.{g,r} G), A.obj.IsIrreducible →
      (E.IsAubertDual A.obj B.obj ↔ Nonempty (E.aubertAction.{g,r}.obj A ≅ B)) ∧
      (B.obj.IsIrreducible → (E.IsAubertDual A.obj B.obj ↔ Detects E A B))) ∧
  (∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}} {x x' : Key K}
    (p : B.Presentation x) (q : B.Presentation x') (R : T.Operators)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] {E : RationalRealization F (B.group x).X}
    {e : (B.group x).X ≃ₜ* (B.group x').X}
    (D : Position E e (R.model q) (R.model p))
    (ho : RationalAubertOppositeInductionStatement.{g,r}) (y : q.Class) (c : p.Class),
    let U := coefficient R q y
    let V := coefficient R p c
    AtClasses p q R D ho y c ↔
      (p.t = 1 → D.Analytic U V (w := R.lift q q.flipAll.toWeyl)
        (w' := R.lift p p.flipAll.toWeyl) (R.op q q.flipAll y) (R.op p p.flipAll c) ho) ∧
      (p.t ≠ 1 → Detects (D.P.realizeLevi D.m) (pull D.k U) V))

end Langlands.Endoscopy.CoTempered
