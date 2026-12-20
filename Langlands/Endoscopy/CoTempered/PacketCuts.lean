import Langlands.Endoscopy.CoTempered.StagePaths

/-! # Building towers from cuts of packet presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (A : PacketCoordinates B) (R : D.Operators) (H : MaximalTests R)

/-- Presentations with the same coordinates as the packet stages. -/
abbrev Family := ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ},
  Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop

/-- A stage with the packet realization, the two sets of operator identities
and the required tests if there is just one block. -/
inductive Prepared : A.Family where
  | stage {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N)
      (L : A.Row p.residual) (M : A.Row x) (T : Action R p) (J : LiftData L M T)
      (F : BlockData A p) (hr : R.Realizes p N) (hm : (B.packet x).MultiplicityFree)
      (hn : Normalized R p) (he : ResidualScalars R p) (ht : p.t = 1 → H p N S) :
      Prepared (J.stage N F S)

/-- Each presentation with at least two blocks admits a cut with the stated
maps of smooth inductions and a normalized merged general linear action. -/
def ClosedUnderCuts (C : A.Family) : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}
    (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)), C P →
    (∃ Q : P.Permutations, Q.Normalized) ∧
    ∃ (U : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks)
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1),
        C I ∧ C O ∧ Nonempty (StageMaps P I O)

/-- A cut-closed collection of packet stages containing the specified
splitting at its root. There are no choices of paths or towers in the data. -/
def AdmitsCuts {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N) : Prop :=
  Normalized R p ∧ ∃ (C : A.Family) (L : A.Row p.residual) (M : A.Row x)
    (T : Action R p) (J : LiftData L M T) (F : BlockData A p),
      C (J.stage N F S) ∧ A.ClosedUnderCuts C ∧
      ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}
        (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t),
        C P → A.Prepared R H P

end PacketCoordinates

/-- Reduction of tower existence to the one-cut comparisons of inductions
on the packet models. -/
def PacketCutsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) (H : MaximalTests R) (A : PacketCoordinates B)
    {x : Key K} (p : B.Presentation x) (N : p.Counts) (S : R.Splitting p N),
    A.AdmitsCuts R H p N S → HasTower.{u,v,w,i,g,r,o,a,o,i,max g (r+1)} R p N S H

end Langlands.Endoscopy.CoTempered
