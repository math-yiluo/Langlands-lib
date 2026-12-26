import Langlands.Endoscopy.CoTempered.InitialMovement
import Langlands.Endoscopy.CoTempered.StarTableInduction

/-! # The exact class of an actual induction column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical

universe t v k i g r o w u

/-- The entire column is concentrated at the group of any chosen lift.
For an admissible finite-length induction its weighted sum of packet
classes there is the exact class of that normalized induction. -/
def InitialColumnClassStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (b : W) (d : ℕ)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)), D.Tower → D.ActualInduction b d I →
    ∀ (q : TableIrr B) (H : B.C.G) (P : TableLevi B E H q.1 (D.rank b)),
      D.levi H (D.rank b) q.1 = some P →
      let X := P.induced (D.seg b d) q.2
      X.IsAdmissible → ∀ h : X.HasFiniteLength,
      let x := I (single q 1)
      (∀ y, x y ≠ 0 → y.1 = H) ∧
      InitialColumn.classes (B := B) H (InitialColumn.packetClass (B.Y.group H)) x =
        ofRepresentation X h

end Langlands.Endoscopy.CoTempered
