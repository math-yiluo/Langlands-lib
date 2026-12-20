import Langlands.Endoscopy.CoTempered.GoodPartAubert
import Langlands.Endoscopy.CoTempered.BadInduction

/-! # The source of an irreducible induction in an assigned packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet StandardModules
open scoped Classical

universe u v w i g r o l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {G : LocalGroup.{g}}

/-- The class induced from a given packet occurrence, with an actual intertwining
isomorphism to the chosen irreducible model. -/
def InducesClass (B : PacketTable.{u,v,w,i,g,r,o} K) (x y : Key K)
    (A : ParabolicModel (B.group x).X (G.X × (B.group y).X)) (γ : G.Irr.{g,r})
    (k : (B.packet y).Occ) (π : (B.group x).Irr.{g,r}) : Prop :=
  Nonempty ((singleInd A γ ((B.packet y).label k)).Equiv ((B.group x).model π).representation)

/-- Tempered branching, irreducibility and compatibility of induction with
Aubert duality. The comparisons are made before choosing an occurrence in
the larger packet. -/
structure AubertInduction (B : PacketTable.{u,v,w,i,g,r,o} K)
    (R : InfinitesimalData.{u,v,w,l} B.C) (J : B.Duality) (x y : Key K)
    (A : ParabolicModel (B.group x).X (G.X × (B.group y).X)) (γ : G.Irr.{g,r}) where
  X : B.AubertRow R x
  Y : B.AubertRow R y
  assigned : X.Assigned J
  assigned' : Y.Assigned J
  temp : B.TemperedSubset X.swap.original
  f : (B.P y).family.Full →+ (B.P x).family.Full
  gen : ∀ j k, (B.P x).block j = (B.P y).block k →
    f ((B.P y).family.gen k) = (B.P x).family.gen j
  I : B.S.Irr (B.P y).group → B.S.Irr (B.P x).group →₀ ℂ
  branch : Y.swap.old.Branching X.swap.old f I
  commute : ∀ k, ∃ π, I (Y.swap.old.label k) = Finsupp.single π 1 ∧
    Nonempty ((singleInd A γ (J.dual _ (Y.swap.old.label k))).Equiv
      ((B.group x).model (J.dual _ π)).representation)

/-- Every class on the large side has a unique inducing occurrence, and
induction preserves the character at every matching good block. -/
def GoodPartSourceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {G : LocalGroup.{g}}
    {R : InfinitesimalData.{u,v,w,l} B.C} {J : B.Duality} {x y : Key K}
    {A : ParabolicModel (B.group x).X (G.X × (B.group y).X)} {γ : G.Irr.{g,r}},
    DeletesBad B x y → AubertInduction B R J x y A γ →
    (∀ k, ∃ π, InducesClass B x y A γ k π) ∧
    ∀ j, (∃! k, InducesClass B x y A γ k ((B.packet x).label j)) ∧
      ∀ k, InducesClass B x y A γ k ((B.packet x).label j) → SamePairing B x y j k

end Langlands.Endoscopy.CoTempered
