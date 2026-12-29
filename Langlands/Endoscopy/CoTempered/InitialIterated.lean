import Langlands.Endoscopy.CoTempered.StarInducedColumns
import Langlands.Endoscopy.CoTempered.StarMiddleImage
import Langlands.Endoscopy.CoTempered.InitialForms

/-! # Iteration of a unitary induction column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General GeneralLinear MeasureTheory
open _root_.CategoryTheory
open scoped Classical
universe t v k i g r o w e

namespace InitialIterated
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} {E : Type e} [Field E]
    [TopologicalSpace E] {n : ℕ} {H R : B.C.G}

/-- The residual representation at an intermediate stage can be reducible. -/
def step (L : TableLevi B E H R n) (S : SmoothRep.{0,e,max g r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,max g r} ℂ (B.Y.group R).X ⥤ SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  L.tensorLeft S ⋙ normalizedInductionFunctor L.decomp L.closed

/-- Successive listed Levis from a fixed irreducible residual label. -/
inductive Stages (D : TableJacquetData B E W) (S : SmoothRep.{0,e,max g r} ℂ (GeneralLinear n E))
    (q : TableIrr B) : ℕ → (H : B.C.G) → SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X → Prop where
  | start : Stages D S q 0 q.1 ((B.Y.group q.1).model q.2)
  | more {m H R} {X : SmoothRep.{0,g,max g r} ℂ (B.Y.group R).X} {L : TableLevi B E H R n} :
      Stages D S q m R X → D.levi H n R = some L → Stages D S q (m+1) H ((step L S).obj X)

end InitialIterated

/-- Compute all constituent counts of the iterated induction, together
with its admissibility, finite length and invariant positive form. -/
def InitialIteratedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g e r,o} K}
    [∀ H, SecondCountableTopology (B.Y.group H).X] {W : Type w}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (D : TableJacquetData B E.Carrier W) {n : ℕ}
    (S : SmoothRep.{0,e,max g e r} ℂ (GeneralLinear n E.Carrier))
    (I : Module.End ℕ (TableIrr B →₀ ℕ)), S.IsAdmissible → IsUnitarizable S.representation →
    (∀ H (x : (B.Y.group H).X), Measure.modularCharacter x = 1) →
    (∀ H R L, D.levi H n R = some L → L.InductionTopology ∧ Jacquet.Localization.IsLimitOfCompactSubgroups L.U) →
    TableJacquetData.InducedColumns.{t,v,k,i,g,max e r,o,w,e} D S I →
    ∀ (q : TableIrr B), (B.Y.group q.1).Unitary q.2 →
    ∀ (m : ℕ) (H : B.C.G) (Y : SmoothRep.{0,g,max g e r} ℂ (B.Y.group H).X),
    InitialIterated.Stages.{t,v,k,i,g,max e r,o,w,e} D S q m H Y →
    StarConstituents Y ((I ^ m) (Finsupp.single q 1)) ∧ IsUnitarizable Y.representation

end Langlands.Endoscopy.CoTempered
