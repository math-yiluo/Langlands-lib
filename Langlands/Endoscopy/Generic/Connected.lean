import Langlands.Endoscopy.ECR.Relations

/-! # Connected component signs and the restricted packet distribution -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Packet ECR

universe u v w i g r o b t j

/-- Signs in the connected dual group. In the symplectic and even orthogonal
cases the sign representative is required to have determinant one. -/
def ConnectedSign {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C) (s : A P.I) : Prop :=
  C.kind P.group = .symplectic ∨ C.kind P.group = .evenO → s ∈ P.family.plus

/-- Identify the connected component group with the image of the connected
signs in the full quotient. -/
def PresentsConnected {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C)
    {B : Type b} [AddCommGroup B] (q : B →+ P.family.Full) : Prop :=
  Function.Injective q ∧ ∀ y, (∃ x, q x = y) ↔
    ∃ s, ConnectedSign P s ∧ P.family.centralRelations.mkQ s = y

/-- Character restriction, grouped over each connected label, at a given
connected test. `θ` lists the corresponding connected character evaluations. -/
def RestrictsAt {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : Parameter.{u,v,w,i} C} (R : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) {J : Type j}
    (ρ : R.Occ → J) (f : S.ConnectedTest P.group) (θ : J → ℂ) : Prop :=
  ∀ a, ∑ d : {d : R.Occ // ρ d = a}, S.theta P.group (R.label d.val) f.val =
    ((C.kind P.group).index : ℂ) * θ a

/-- The connected component presentations, lifts for proper factorizations,
and the normalized weighted sum on connected tests in the tempered case. -/
def ConnectedDistributionStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C),
  (C.kind P.group ≠ .evenO →
    (C.kind P.group = .symplectic → P.family.det (z P.I) = 1) →
      PresentsConnected P (AddMonoidHom.id P.family.Full)) ∧
  (C.kind P.group = .evenO → ∀ hz : P.family.det (z P.I) = 0,
    PresentsConnected P (P.family.evenMap hz).toAddMonoidHom) ∧
  ∀ {B : Type b} [AddCommGroup B] (q : B →+ P.family.Full), PresentsConnected P q →
    (∀ x, x ≠ 0 → ∃ s, ConnectedSign P s ∧ P.family.centralRelations.mkQ s = q x ∧
      P.family.centralRelations.mkQ s ≠ 0) ∧
    ∀ {S : Spectrum.{u,v,w,g,r} C} (R : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
      {Irr : Type t} (Q : PairedPacket.{t,b,j} Irr B) (ρ : R.Occ → Q.Occ),
      P.sArthur = 0 →
      (∀ d x, R.pairing d (q x) = Q.pairing (ρ d) x) →
      ∀ (f : S.ConnectedTest P.group) (θ : Q.Occ → ℂ), RestrictsAt R ρ f θ →
        S.connectedValue P R f = ∑ a, θ a ∧
        ∀ s x, ConnectedSign P s → P.family.centralRelations.mkQ s = q x →
          S.Support P s f.val ∧
          S.distribution P R s f.val = ∑ a, Q.pairing a x * θ a

end Langlands.Endoscopy.Generic
