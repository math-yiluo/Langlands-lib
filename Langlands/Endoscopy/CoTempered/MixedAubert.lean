import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.CoTempered.MixedInduction

/-! Relating the induction data of Lemma 7.6.1 to a presentation on the Aubert dual side. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Langlands.Endoscopy.Classification SmoothRep
open scoped Classical

universe u v w i g r o z c s t j l
namespace MixedAubert

/-- Keep the occurrence set and pairing, forgetting the admissibility proof in the label. -/
def classes {G : LocalGroup.{g}} {A : Type i} [AddCommGroup A]
    (P : PairedPacket.{_,i,o} (LocalGroup.Irr.{g,r} G) A) :
    PairedPacket.{_,i,o} (IrreducibleIsoClass.{0,g,r} ℂ G.X) A where
  Occ := P.Occ
  label j := (P.label j).val
  pairing := P.pairing

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
  (p : B.Presentation x) (N : p.Counts)

/-- View an induction on admissible classes as one on all irreducible classes.
There are no marked summands at an inadmissible class. -/
def counts : InductionData.{_,_,i,i,o,o,o}
    (classes (G := B.group p.residual) (B.packet p.residual))
    (classes (G := B.group x) (B.packet x)) where
  Summand a := Σ h : PLift (IsAdmissible a.exists_eq.choose.representation),
    N.Summand ⟨a,h.down⟩
  finiteSummand _ := inferInstance
  label a b := (N.label ⟨a,b.1.down⟩ b.2).val
  matchOcc := {
    toFun := fun j => N.matchOcc ⟨j.1, j.2.2⟩
    invFun := fun j =>
      let k := N.matchOcc.symm j
      ⟨k.1, ⟨⟨((B.packet p.residual).label k.1).property⟩, k.2⟩⟩
    left_inv := by
      rintro ⟨j,⟨⟨h⟩,b⟩⟩
      dsimp only
      rw [Equiv.symm_apply_apply]
    right_inv := by
      intro j
      exact N.matchOcc.apply_symm_apply j }
  preserves j := congrArg Subtype.val (N.preserves ⟨j.1,j.2.2⟩)

variable (q : B.Presentation y) (H : q.Counts)

/-- A signed character identity for parabolic induction and Aubert duality.
`p` is the presentation on the original side and `q` on the side with a tempered GL block. -/
structure Comparison where
  residual : LocalGroup.Irr.{g,r} (B.group p.residual) ↪ LocalGroup.Irr.{g,r} (B.group q.residual)
  ambient : LocalGroup.Irr.{g,r} (B.group x) ↪ LocalGroup.Irr.{g,r} (B.group y)
  support : ∀ a ∈ (B.packet p.residual).Support, residual a ∈ (B.packet q.residual).Support
  sign : LocalGroup.Irr.{g,r} (B.group x) → ℂ
  scalar : p.Class → ℂ
  sign_sq : ∀ b, sign b ^ 2 = 1
  scalar_sq : ∀ a, scalar a ^ 2 = 1
  commute : ∀ (a : p.Class) (f : B.S.Test (B.P y).group),
    (∑ j, sign (N.label a.val j) * B.S.theta _ (ambient (N.label a.val j)) f) =
      scalar a * ∑ j, B.S.theta _ (H.label (residual a.val) j) f
end MixedAubert

/-- The induction conditions of Lemma 1.10.2 for the specified presentations on both sides. -/
def MixedAubertStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    (p : B.Presentation x) (N : p.Counts) (q : B.Presentation y) (H : q.Counts)
    {Z : Type z} (A : MixedBlocks Z)
    (_inputs : MixedInputs.{z,g,r,g,r,i,i,c,o,o,o,s,t,j,l} A (MixedAubert.counts q H))
    (J : MixedAubert.Comparison p N q H), B.Independent y →
    H.MultiplicityFree ∧ H.Disjoint ∧ N.MultiplicityFree ∧ N.Disjoint ∧
      ∀ a : p.Class, (summands fun b => J.ambient (N.label a.val b)) =
        summands (H.label (J.residual a.val))

end Langlands.Endoscopy.CoTempered
