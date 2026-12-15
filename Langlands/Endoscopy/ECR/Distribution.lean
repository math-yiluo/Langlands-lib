import Langlands.Endoscopy.ECR.Split

/-! # Packet distributions on the full group and its identity component -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet

universe u v w i g r o

/-- The index `[G : G°]` in the four families of AGIKMS §1.2. -/
def Kind.index : Kind → ℕ
  | .evenO => 2
  | _ => 1

/-- Function spaces, unitary irreducible classes and their character evaluations. -/
structure Spectrum (C : Catalog.{u,v,w}) where
  Point : C.G → Type g
  inIdentity : ∀ G, Point G → Prop
  connected : ∀ G, C.kind G ≠ .evenO → ∀ x, inIdentity G x
  test : ∀ G, (Point G → ℂ) → Prop
  Irr : C.G → Type r
  theta : ∀ G, Irr G → {f : Point G → ℂ // test G f} → ℂ

namespace Spectrum
variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C)

/-- Full tests. -/
abbrev Test (G : C.G) := {f : S.Point G → ℂ // S.test G f}

/-- Tests on the identity component, extended by zero. -/
abbrev ConnectedTest (G : C.G) :=
  {f : S.Test G // ∀ x, ¬ S.inIdentity G x → f.val x = 0}

/-- For the even orthogonal group the allowed component is determined by `s`. -/
def Support (P : Parameter.{u,v,w,i} C) (s : A P.I) (f : S.Test P.group) : Prop :=
  C.kind P.group = .evenO →
    (s ∈ P.family.plus → ∀ x, ¬ S.inIdentity P.group x → f.val x = 0) ∧
    (s ∉ P.family.plus → ∀ x, S.inIdentity P.group x → f.val x = 0)

/-- A packet over the component quotient for one parameter. -/
abbrev PacketAt (P : Parameter.{u,v,w,i} C) :=
  PairedPacket.{r,i,o} (S.Irr P.group) P.family.Full

/-- Normalized sum over the occurrences at `s sψ` in additive notation. -/
def distribution (P : Parameter.{u,v,w,i} C) (packet : S.PacketAt P)
    (s : A P.I) (f : S.Test P.group) : ℂ :=
  (↑(C.kind P.group).index : ℂ)⁻¹ *
    ∑ j : packet.Occ, packet.pairing j (P.family.centralRelations.mkQ (s + P.sArthur)) *
      S.theta P.group (packet.label j) f

/-- The sum in ECR1, also used on each factor in ECR2. -/
def connectedValue (P : Parameter.{u,v,w,i} C) (packet : S.PacketAt P)
    (f : S.ConnectedTest P.group) : ℂ := S.distribution P packet 0 f.val

/-- The pure tensor of the two connected tests in zero-extension coordinates. -/
def tensor {G H : C.G} (f : S.ConnectedTest G) (h : S.ConnectedTest H) :
    S.Point G × S.Point H → ℂ := fun x => f.val.val x.1 * h.val.val x.2

end Spectrum
end Langlands.Endoscopy.ECR
