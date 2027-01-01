import Langlands.Endoscopy.CoTempered.OrderedCutModels
import Langlands.Endoscopy.Classification.LocalAubertTwists
import Langlands.Endoscopy.Classification.AubertOrderedAtlas

/-! # Ordered cuts at equal embedding indices -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers OrderedCutModels
open scoped Classical
universe u v w i g r o a
set_option maxHeartbeats 2200000

namespace MixedMeasuredIndex
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Use one representative of the induced embedding for each ordered list
of three groups and two twists. No uniqueness of induced embeddings is needed. -/
def Fixed : Prop :=
  ∃ pick : ∀ G H I χ ψ, Nonempty {e // D.transfer.induced G H I χ ψ e} →
      {e // D.transfer.induced G H I χ ψ e},
    ∀ x s, let c := D.choice x s
      c.xi = (pick _ _ _ c.pos.factor.eta c.neg.factor.eta ⟨⟨c.xi,c.induced⟩⟩).val

/-- The two representatives agree on their component and ordered side data. -/
structure Same (x : Key K) (q : A (B.P x).I) (y : Key K) (s : A (B.P y).I) : Prop where
  group : (B.P x).group = (B.P y).group
  component : (B.P x).family.det q = (B.P y).family.det s
  pos : (D.choice y s).pos.key.G = (D.choice x q).pos.key.G
  neg : (D.choice y s).neg.key.G = (D.choice x q).neg.key.G
  posTwist : (D.choice y s).pos.factor.eta = (D.choice x q).pos.factor.eta
  negTwist : (D.choice y s).neg.factor.eta = (D.choice x q).neg.factor.eta

end MixedMeasuredIndex
open MixedMeasuredIndex

/-- Choose the embeddings coherently with both sides fixed. For a table
already using such a choice, transport the cut data and the weighted rows. -/
def MixedMeasuredIndexStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}),
    (∃ j : ∀ y t, B.Choice D.transfer y t,
      (∀ y t, (j y t).pos = (D.choice y t).pos ∧ (j y t).neg = (D.choice y t).neg) ∧
      Fixed (D.vary j)) ∧
    (Fixed D → ∀ {x y : Key K} {q : A (B.P x).I} {s : A (B.P y).I}, Same D x q y s →
      Orbital.Atlas.orderedIndex D x q = Orbital.Atlas.orderedIndex D y s ∧
      ∀ Z : D.OrderedCuts y s, ∃ Y : D.OrderedCuts x q,
        HEq Y.ambient Z.ambient ∧ HEq Y.pos Z.pos ∧ HEq Y.neg Z.neg ∧ HEq Y.rows Z.rows ∧
        HEq Y.leviOrbits Z.leviOrbits ∧ HEq Y.groupOrbits Z.groupOrbits ∧
        HEq (triples Y.groupOrbits) (triples Z.groupOrbits))

#check MixedMeasuredIndex.Fixed
#check MixedMeasuredIndex.Same
#check MixedMeasuredIndexStatement
end Langlands.Endoscopy.CoTempered
