import Langlands.Endoscopy.CoTempered.ChartChoice

/-! # Transport of operator descents to all splittings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u v w i g r o a

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y)

/-- Permutation comparisons on the selected splittings. -/
def ChosenPermutations : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    Chosen C x p P → ∃ Q : P.Permutations, Q.Normalized

/-- The two reflection comparisons on triples of selected splittings. -/
def ChosenStageMaps : Prop :=
  ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1),
      Chosen C x p P → Chosen C y q I → Chosen C x s O →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      Nonempty (StageMaps P I O)

end PacketCoordinates
open PacketCoordinates

/-- Permutation data transfer without any separation hypothesis. The stage
maps transfer using multiplicity-freeness of the intermediate packets. -/
def ChartTransportStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y),
    (ChosenPermutations C → ChartPermutations Y) ∧
    ((∀ x : Key K, InRange G x → (B.packet x).MultiplicityFree) →
      ChosenStageMaps C → ChartDescent Y)

end Langlands.Endoscopy.CoTempered
