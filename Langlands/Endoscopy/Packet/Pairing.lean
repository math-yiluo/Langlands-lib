import Langlands.Endoscopy.Packet.Occurrence
import Mathlib.Algebra.Group.AddChar
import Mathlib.Basic.Complex.Basic

/-! # Packets with an individual pairing for each occurrence

AGIKMS §1.6 and Lemma 1.10.2. The label type can be any type of
irreducible classes, including a type of outer orbits when appropriate.
-/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Packet

universe u v w w' t

/-- A finite family over `Irr` with characters of the additive group `B`. -/
structure PairedPacket (Irr : Type u) (B : Type v) [AddCommGroup B] where
  Occ : Type w
  [fintypeOcc : Fintype Occ]
  label : Occ → Irr
  pairing : Occ → AddChar B ℂ

attribute [instance] PairedPacket.fintypeOcc

/-- Factorization of a character through a specified quotient map. -/
def CharacterDescends {B : Type v} [AddCommGroup B] {C : Type t} [AddCommGroup C]
    (q : B →+ C) (χ : AddChar B ℂ) : Prop :=
  ∃ χ' : AddChar C ℂ, ∀ b, χ b = χ' (q b)

namespace PairedPacket

variable {Irr : Type u} {B : Type v} [AddCommGroup B] (P : PairedPacket.{u,v,w} Irr B)

/-- Occurrences of an irreducible class. -/
abbrev Fiber (σ : Irr) := {i : P.Occ // P.label i = σ}

/-- Multiplicity in the underlying multiset. -/
def multiplicity (σ : Irr) : ℕ := Fintype.card (P.Fiber σ)

/-- No class occurs twice. -/
def MultiplicityFree : Prop := Function.Injective P.label

/-- Characters are constant on each fiber of the label map. -/
def ConstantOnFibers : Prop := ∀ i j, P.label i = P.label j → P.pairing i = P.pairing j

/-- The coefficient of the character of `σ` in the sum weighted by `b`. -/
def fiberSum (σ : Irr) (b : B) : ℂ := ∑ i : P.Fiber σ, P.pairing i.val b

/-- Descent is tested separately on each occurrence, even for repeated labels. -/
def DescendsAlong {C : Type t} [AddCommGroup C] (q : B →+ C) : Prop :=
  ∀ i, CharacterDescends q (P.pairing i)

/-- Pull back all characters, with the label map and occurrences unchanged. -/
def pullback {C : Type t} [AddCommGroup C] (q : C →+ B) : PairedPacket.{u,t,w} Irr C where
  Occ := P.Occ
  label := P.label
  pairing i := (P.pairing i).compAddMonoidHom q

/-- Agreement up to reindexing, allowing equivalences of class and group types. -/
def Matches {Irr' : Type*} {C : Type t} [AddCommGroup C]
    (Q : PairedPacket.{_,t,w'} Irr' C) (labels : Irr ≃ Irr') (groups : B ≃+ C) : Prop :=
  ∃ f : P.Occ ≃ Q.Occ, (∀ i, Q.label (f i) = labels (P.label i)) ∧
    ∀ i b, Q.pairing (f i) (groups b) = P.pairing i b

end PairedPacket

namespace GoodFamily

variable {ι : Type v} [Fintype ι] (F : GoodFamily ι) {Irr : Type u}

/-- Packet descent from `Aψ` to `𝒜ψ`. -/
def PacketDescends (P : PairedPacket.{u,v,w} Irr (A ι)) : Prop :=
  P.DescendsAlong F.centralRelations.mkQ.toAddMonoidHom

/-- View quotient pairings as pairings on the occurrence module. -/
def onOccurrences (P : PairedPacket.{u,v,w} Irr F.Full) : PairedPacket.{u,v,w} Irr (A ι) :=
  P.pullback F.centralRelations.mkQ.toAddMonoidHom

/-- Restrict the full even orthogonal pairing to the connected presentation.
The labels stay in `Irr` and no orbit map is implicit. -/
def onSOEven (hz : F.det (z ι) = 0) (P : PairedPacket.{u,v,w} Irr (F.OEven hz)) :
    PairedPacket.{u,v,w} Irr (F.SOEven hz) :=
  P.pullback (F.evenMap hz).toAddMonoidHom

end GoodFamily
end Langlands.Endoscopy.Packet
