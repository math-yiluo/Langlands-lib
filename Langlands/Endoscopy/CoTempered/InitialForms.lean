import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Endoscopy.ECR.TemperedBlocks

/-! # Unitary induction from a singleton in the packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR.SymmetricBlocks GeneralLinear MeasureTheory
universe t v k i g r o e z

/-- At a singleton segment the unitary datum supplies the representation
properties and the GL form for normalized induction. -/
def InitialFormsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {n : ℕ} (Y : SmoothRep.{0,e,max g r} ℂ (GeneralLinear n E.Carrier))
    (c : TemperedBlock.{e,max e z} ({} : E.TopologicalData)),
    c.l = 1 → Nonempty (CuspidalRealization c.segment.last Y.representation) →
    0 < n ∧ Y.IsIrreducible ∧ IsSupercuspidal Y.representation ∧ IsUnitarizable Y.representation ∧
    ∀ {H H' : B.C.G} [SecondCountableTopology (B.Y.group H).X]
      (L : TableLevi B E.Carrier H H' n) (τ : B.S.Irr H'),
      IsClosed (L.P : Set (B.Y.group H).X) → Continuous L.decomp.projection →
      CompactSpace (Induction.LeftQuotient L.P) → Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
      (∀ x : (B.Y.group H).X, Measure.modularCharacter x = 1) →
      (∀ y : (B.Y.group H').X, Measure.modularCharacter y = 1) →
      (B.Y.group H').Unitary τ → IsUnitarizable (L.induced Y τ).representation

end Langlands.Endoscopy.CoTempered
