import Langlands.Endoscopy.Outer.WhittakerTraceStatement
import Langlands.Endoscopy.Tempered.OuterPairingStatement

/-! # Detection from the three families of character evaluations -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet Tempered

universe u v w i g r o a

/-- An indicator with a unique contributing occurrence. -/
def Single {I : Type o} (b : I → ℂ) : Prop :=
  ∃ j, b j = 1 ∧ ∀ k, k ≠ j → b k = 0

/-- Evaluate the stable sums on a matching tensor and the full trace on
an arbitrary family. In particular, detection follows as soon as the family
contains every label of the full packet. -/
def PacketDetectionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I)
    {ε : (B.group x).X} {U : Subgroup (B.group x).X} {χ : U →* ℂˣ}
    (h : Preserves ε U χ) {J : Type o} (π : J → LocalGroup.Irr.{g,r} (B.group x))
    (b : (D.E x s).posPacket.Occ → ℂ) (c : (D.E x s).negPacket.Occ → ℂ)
    (f : B.S.Test (B.P x).group) (y : (D.E x s).Tests),
    ε ^ 2 = 1 → (∀ j, AtMostOne U χ ((B.group x).model (π j)).representation) →
    B.C.kind (D.E x s).split.pos.param.group = .symplectic →
    B.C.kind (D.E x s).split.neg.param.group = .symplectic →
    (D.E x s).split.pos.param.sArthur = 0 → (D.E x s).split.neg.param.sArthur = 0 →
    Single b → Single c → B.S.Support (B.P x) s f → (D.E x s).Matches f y →
    (∀ j, B.S.theta (B.P x).group (π j) f =
      whittakerTrace h ((B.group x).model (π j)).representation) →
    (∀ j, B.S.theta (D.E x s).split.pos.param.group ((D.E x s).posPacket.label j) y.1.val = b j) →
    (∀ j, B.S.theta (D.E x s).split.neg.param.group ((D.E x s).negPacket.label j) y.2.val = c j) →
    (D.E x s).value y = 1 ∧
    (∀ j, ActsBy ε U χ ((B.group x).model (π j)).representation
      (B.S.theta (B.P x).group (π j) f)) ∧
    ((∀ i : (B.packet x).Occ, ∃ j, π j = (B.packet x).label i) →
      DetectsOuterGeneric B x D s ε U χ)

end Langlands.Endoscopy.Outer
