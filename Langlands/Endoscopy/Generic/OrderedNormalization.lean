import Langlands.Endoscopy.Generic.OrderedProduct

/-! # Change of normalization at one ordered pair -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis ECR
open PacketTable.Transfers CoTempered.OrderedResidual
universe u v w i g r o a

namespace OrderedNormalization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I)

/-- For a fixed splitting, scale the source test in the matching relation. -/
def transfer (c : ℂˣ) : Transfer.{u,v,w,g,max g (r+1),a} B.S :=
  { D.transfer with
    matching := fun G H K ξ f k =>
      D.transfer.matching G H K ξ ((c : ℂ) • (f : SchwartzBruhat (B.Y.group G).X)) k }

def choice (c : ℂˣ) : B.Choice (transfer D c) x s :=
  ⟨(D.choice x s).pos, (D.choice x s).neg, (D.choice x s).xi, (D.choice x s).induced⟩

/-- The scalar only compares pairings at the class used in this sum. -/
def PairingScale (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P x)) (c : ℂˣ) : Prop :=
  let b := (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)
  ∃ e : L.Occ ≃ (B.packet x).Occ, ∀ d, L.label d = (B.packet x).label (e d) ∧
    L.pairing d b = (c : ℂ) * (B.packet x).pairing (e d) b

/-- Conditions for passing from single tensors to all supported product tests. -/
def ProductCondition : Prop :=
  Subsingleton (B.Y.group (D.E x s).split.pos.param.group).identity ∨
  Subsingleton (B.Y.group (D.E x s).split.neg.param.group).identity ∨
  ∃ Y : D.OrderedCuts x s, ProductRows Y ∧ Y.GridSpan

end OrderedNormalization

open OrderedNormalization

/-- Pure ECR2 at the base packet and product transfer after normalization. -/
def OrderedNormalizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I),
    (∀ Y : D.OrderedCuts x s, Geometry Y → ProductRows Y ∧ ProductCondition D x s) ∧
    PairingScale B x s (B.packet x) 1 ∧
    (ProductCondition D x s →
      ∀ (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P x)) (c : ℂˣ),
      PairingScale B x s L c →
      (ECR2Statement (B.packet x) (D.E x s) ↔ ProductECR B L (B.endoscopic (choice D x s c))))

end Langlands.Endoscopy.Generic
