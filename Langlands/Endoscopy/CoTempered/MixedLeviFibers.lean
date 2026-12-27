import Langlands.Endoscopy.CoTempered.SignedNormalization

/-! # Identity Weyl extensions and repeated inducing labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates
universe u v w i g r o a

/-- Test the extension only at the identity Weyl element, on the Arthur
vector and on the individual block generators of the residual parameter. -/
def MixedLeviInvolutions {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) : Prop :=
  ∀ (s : A (B.P p.residual).I), s = (B.P p.residual).sArthur ∨ (∃ j, s = Packet.e j) →
    ∀ c : p.Class, Function.Involutive
      (R.extension p 1 ((B.P p.residual).family.centralRelations.mkQ s) c).toLinearEquiv

/-- From the product comparison and the indicated identity Weyl tests,
recover a common character on each inducing class and the normalized action.
The residual packet may have repeated labels. -/
def MixedLeviFibersStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x), B.Paired p.residual → D.ECR2 p.residual →
    SignedData R p → MixedLeviInvolutions R p →
    (B.packet p.residual).ConstantOnFibers ∧ Normalized R p ∧ ResidualScalars R p

#check MixedLeviFibersStatement
end Langlands.Endoscopy.CoTempered
