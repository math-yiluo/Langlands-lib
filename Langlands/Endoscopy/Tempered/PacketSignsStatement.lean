import Langlands.Endoscopy.Tempered.WeakPacket

/-! # Reading multiplicity-space signs on packet occurrences -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization

universe i s u

/-- The local good classes index exactly the active determinant coordinates,
with dimension and number of occurrences read before passing to parity. -/
structure WeakGlobalization.Signs.Classes {I : Type i} [Fintype I] (B : Signs I)
    {ι : Type u} [Fintype ι] (F : Packet.GoodFamily ι) where
  tag : F.Class ↪ I
  active : ∀ j, B.Active j ↔ ∃ c, tag c = j
  dim : ∀ c, B.dim (tag c) = F.classDim c
  mult : ∀ c, B.mult (tag c) = Fintype.card {j // F.classOf j = c}

/-- The presentation injects into the full quotient. Every determinant vector
has occurrence representatives, all with the required packet image, and in
the determinant kernel whenever the dual group imposes this constraint. -/
def PacketSignsStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {B : Signs I} (Q : B.Presentation.{i,s})
    {ι : Type u} [Fintype ι] {F : Packet.GoodFamily ι} (C : B.Classes F),
  ∃ mark : Q.S →ₗ[Bit] F.Full, Function.Injective mark ∧ ∀ a : B.raw,
    (∃ x : Packet.A ι, ∀ c, F.collapse x c = a.val (C.tag c)) ∧
    ∀ x : Packet.A ι, (∀ c, F.collapse x c = a.val (C.tag c)) →
      mark (Q.project a) = F.centralRelations.mkQ x ∧ (B.special = true → x ∈ F.plus)

end Langlands.Endoscopy.Tempered
