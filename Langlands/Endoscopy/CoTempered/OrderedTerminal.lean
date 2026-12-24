import Langlands.Endoscopy.CoTempered.SwapDeterminant
import Langlands.Endoscopy.CoTempered.ComponentSingle

/-! # Terminal degrees and determinant partners in a swapped row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted Packet
open MeasureTheory _root_.CategoryTheory ComponentEuler
open scoped Classical

universe u v w i g r o j

namespace OrderedTerminal

/-- A single signed complex and the split center ranks on an old row.
The support degree may be chosen separately for each occurrence. -/
def Terms {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (X : B.Swap x)
    (D : IndexTwo (B.group x).identity.toSubgroup) (M : (B.group x).AubertModels.{g,max g r}) :
    Prop :=
  ∃ (_ : LocallyCompactSpace (B.group x).identity.toSubgroup)
    (_ : NonarchimedeanGroup (B.group x).identity.toSubgroup)
    (ι : Type j) (_ : Fintype ι) (_ : LinearOrder ι) (C : D.TerminalData ι)
    (Z : CenterRanks) (μ : Measure (B.group x).identity.toSubgroup) (_ : μ.IsHaarMeasure),
      ∀ b : X.old.Occ, ∃ m : ℕ, LabelTerms C M (X.old.label b) m Z μ

end OrderedTerminal

set_option maxHeartbeats 1800000 in
/-- Isomorphic restrictions force equality of the terminal degrees.
For the old row this supplies the terminal pair for every determinant twist. -/
def OrderedTerminalStatement : Prop :=
  (∀ {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type j} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max g r}) (Z : CenterRanks) (μ : Measure L.identity.toSubgroup)
    [μ.IsHaarMeasure] (π ρ : L.Irr.{g,max g r}) (m n : ℕ),
    LabelTerms C M π m Z μ → LabelTerms C M ρ n Z μ →
    (SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π) ≅
      SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model ρ)) →
    m = n ∧ TerminalDeterminant.Pair.{g,r,j} D M π ρ) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (X : B.Swap x),
    (B.group x).haar.Regular →
    ∀ (D : IndexTwo (B.group x).identity.toSubgroup) (M : (B.group x).AubertModels.{g,max g r}),
      OrderedTerminal.Terms.{u,v,w,i,g,r,o,j} X D M →
      ∀ (d : B.S.DetTwist (B.P X.original).group) (b c : X.old.Occ),
        (B.packet X.original).label c = d.twist ((B.packet X.original).label b) →
        TerminalDeterminant.Pair.{g,r,j} D M (X.old.label b) (X.old.label c)

end Langlands.Endoscopy.CoTempered
