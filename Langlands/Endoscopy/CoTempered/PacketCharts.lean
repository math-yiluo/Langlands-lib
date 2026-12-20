import Langlands.Endoscopy.CoTempered.PacketCuts

/-! # Cutting a parabolic before choosing its packet splittings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (A : PacketCoordinates B) (R : D.Operators) (G : Index (Quadratic W))

/-- The co-tempered rows in the range of the inductive argument. -/
def InRange (x : Key K) : Prop :=
  (x.G = G ∨ x.G.degree < G.degree) ∧ x.G.CoTempered x.ψ

/-- Coordinates on an induction, independent of the counting data, embeddings
of the summands and normalized action. -/
structure Chart {x : Key K} (p : B.Presentation x) where
  source : A.Row p.residual
  target : A.Row x
  blocks : BlockData A p
  lift : ∀ T : Action R p, LiftData source target T

/-- The packet presentations associated to a single parabolic in its chosen
coordinates. All summand embeddings come from a splitting of this induction. -/
def Chart.models {A : PacketCoordinates B} {R : D.Operators} {x : Key K}
    {p : B.Presentation x} (Y : A.Chart R p)
    (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} Y.source.level Y.target.level p.t) : Prop :=
  ∃ (T : Action R p) (N : p.Counts) (S : R.Splitting p N),
    R.Realizes p N ∧ P = (Y.lift T).stage N Y.blocks S

/-- A choice of induction coordinates at each of the parabolics in range. -/
abbrev Charts := ∀ (x : Key K), InRange G x → ∀ p : B.Presentation x, A.Chart R p

variable {A R G} (Y : A.Charts R G)

/-- The class of models attached to a parabolic. Its two levels and number
of blocks are indices so that inner and outer inductions can share a level. -/
inductive AtParabolic : ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ},
    (Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M t → Prop) → Prop where
  | chart (x : Key K) (hx : InRange G x) (p : B.Presentation x) :
      AtParabolic (Y x hx p).models

/-- The last block can be removed before making any choice of splittings.
The two comparisons concern the merged GL action and induction in stages. -/
def Factors : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ}
    (d : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2) → Prop),
    AtParabolic Y d →
    ∃ (U : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks)
      (i₀ : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1) → Prop)
      (o₀ : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1 → Prop),
      AtParabolic Y i₀ ∧ AtParabolic Y o₀ ∧
      ∀ P, d P → (∃ Q : P.Permutations, Q.Normalized) ∧
        ∀ I O, i₀ I → o₀ O → Nonempty (StageMaps P I O)

end PacketCoordinates

open PacketCoordinates

/-- The packet charts supply a tower with the given one-block tests for
any realization of the top induction. -/
def PacketChartsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) (G : Index (Quadratic W)) (H : MaximalTests R)
    (A : PacketCoordinates B) (Y : A.Charts R G), Factors Y →
    (∀ (x : Key K), InRange G x → R.Compatible x ∧ (B.packet x).MultiplicityFree ∧
      ∀ p : B.Presentation x, Normalized R p ∧ ResidualScalars R p ∧
        (p.t = 1 → ∀ N, R.Realizes p N → ∀ S, H p N S)) →
    ∀ (x : Key K), InRange G x → ∀ (p : B.Presentation x) (N : p.Counts), R.Realizes p N →
      ∀ (S : R.Splitting p N), HasTower.{u,v,w,i,g,r,o,a,o,i,max g (r+1)} R p N S H

end Langlands.Endoscopy.CoTempered
