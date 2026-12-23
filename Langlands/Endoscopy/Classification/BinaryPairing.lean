import Langlands.Endoscopy.Classification.BinaryDouble
import Langlands.Endoscopy.Classification.BinaryCharacters
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Signed occurrence pairing for a doubled character -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Aubert.Twisted Packet LocalGroup

universe g r i o
namespace BinaryPairing

variable {ι : Type i} [Fintype ι] (F : GoodFamily ι)
    (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
    (χ : H.identity.toSubgroup →* ℂˣ)

/-- Two isomorphic good lines, retaining both occurrences. -/
def DoubleBlock : Prop :=
  Fintype.card ι = 2 ∧ (∀ c, F.dim c = 1) ∧ ∀ c d, F.iso.r c d

abbrev PacketModel := PairedPacket.{max g (r+1),i,o} H.Irr.{g,r} F.Full

/-- Conditions on the restriction of the labels and the two indexing maps. -/
def OnWeight (P : PacketModel.{g,r,i,o} F H) : Prop :=
  P.MultiplicityFree ∧ Function.Bijective P.pairing ∧
    ∀ j, H.ContainsLine (P.label j) χ

/-- The same normalization sign relates the two actions to the two pairing
values, at either of the equal component generators. -/
def Signed (P : PacketModel.{g,r,i,o} F H) (k : Bool) : Prop :=
  ∀ c : ι, let s := fun j => reflectionSign k * P.pairing j (F.gen c)
          (∀ j, H.BinaryExtension D χ (P.label j) (s j)) ∧
            H.BinaryDecomposition D χ P.label s

end BinaryPairing
open BinaryPairing

/-- Both choices of orientation can be realized. Conversely the weight and
the two indexing properties suffice to determine the splitting up to this
orientation. In either case the members are unitary for a unitary weight. -/
def BinaryPairingStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] (F : GoodFamily ι), DoubleBlock F →
    ∀ (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
      (χ : H.identity.toSubgroup →* ℂˣ), IsOpen (χ.ker : Set H.identity.toSubgroup) →
      (∀ t, χ (D.conjugation t) = χ t) →
      (∀ k, ∃ P : PacketModel.{g,r,i,o} F H, OnWeight F H χ P ∧ Signed F H D χ P k) ∧
      ∀ P : PacketModel.{g,r,i,o} F H, OnWeight F H χ P →
        (∃ k, Signed F H D χ P k) ∧ ((∀ t, ‖(χ t : ℂ)‖ = 1) → ∀ j, H.Unitary (P.label j))

end Langlands.Endoscopy.Classification
