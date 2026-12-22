import Langlands.Endoscopy.CoTempered.ComponentAssignment
import Langlands.Endoscopy.Tempered.ResidualSpectrumStatement

/-! # Determinant partners of the assigned terminal images -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open scoped Classical
universe u v w i g r o j

namespace TerminalDeterminant

/-- The full terminal functor has one degree and one component correction
on a pair of input classes. Both may depend on the pair. -/
def Pair {L : LocalGroup.{g}} (D : IndexTwo L.identity.toSubgroup)
    (M : L.AubertModels.{g,max g r}) (π ρ : L.Irr.{g,max g r}) : Prop :=
  ∃ (_ : LocallyCompactSpace L.identity.toSubgroup) (_ : NonarchimedeanGroup L.identity.toSubgroup)
    (ι : Type j) (_ : Fintype ι) (_ : LinearOrder ι) (C : D.TerminalData ι)
    (k : ℕ) (χ : L.X →* ℂˣ), L.identity.toSubgroup ≤ χ.ker ∧
    ComponentAssignment.Summand D M π χ
      (((C.fullFunctor.{j,g,r} k).obj (L.model π)).representation) ∧
    ComponentAssignment.Summand D M ρ χ
      (((C.fullFunctor.{j,g,r} k).obj (L.model ρ)).representation)

end TerminalDeterminant

/-- Every determinant twist of the full spectrum commutes with the assigned
Aubert dual on a class and its partner computed by the same terminal functor. -/
def TerminalDeterminantStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x : Key K), (B.group x).haar.Regular →
    ∀ (D : IndexTwo (B.group x).identity.toSubgroup) (M : (B.group x).AubertModels.{g,max g r})
      (d : B.S.DetTwist (B.P x).group) (π : (B.group x).Irr.{g,max g r}),
      TerminalDeterminant.Pair.{g,r,j} D M π (d.twist π) →
      M.dual (d.twist π) = d.twist (M.dual π)

end Langlands.Endoscopy.CoTempered
