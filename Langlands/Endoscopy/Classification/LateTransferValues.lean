import Langlands.Endoscopy.Classification.StablePacketComparison

/-! # Local transfer factors before taking the component sum -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The pairing argument already includes the Arthur shift. -/
def componentTrace (x : Key K) (y : (B.P x).family.Full) (f : (B.group x).IdentityTest) : ℂ :=
  (↑(B.pointIndex (B.P x).group) : ℂ)⁻¹ *
    ∑ j : (B.packet x).Occ, (B.packet x).pairing j y *
      (B.group x).theta ((B.packet x).label j) f.val

namespace Transfers
variable {B} (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Endoscopic products computed on a finite matching decomposition in
irreducible traces. The component representative is unshifted. -/
def TensorValue (x : Key K) (s : A (B.P x).I) (f : (B.group x).IdentityTest) (d : ℂ) : Prop :=
  let T := D.E x s
  ∃ (n : ℕ) (c : Fin n → ℂ) (p : Fin n → (B.group x).IdentityTest) (q : Fin n → T.Tests),
    (∀ l, T.Matches (p l).val (q l)) ∧
    (∀ π : (B.group x).Irr.{g,r}, (B.group x).theta π f.val =
      ∑ l, c l * (B.group x).theta π (p l).val) ∧
    d = ∑ l, c l * B.pointProduct T (q l)

/-- A local term can be supplied by the principal twisted character at zero
or by a tensor decomposition at an allowed representative of the component. -/
def TransferValue (x : Key K) (y : (B.P x).family.Full) (f : (B.group x).IdentityTest)
    (d : ℂ) : Prop :=
  (y = 0 ∧ ∃ h, (D.L x).matching (D.L x).principal h f ∧ d = (D.L x).extendedTheta h) ∨
  ∃ s, (B.P x).family.centralRelations.mkQ s = y ∧
    (x.G.kind = .evenO → s ∈ (B.P x).family.plus) ∧ D.TensorValue x s f d

end Transfers

namespace Globalization
variable {B} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- The distinguished distribution is fixed by the packet and localization. -/
def transferFactors (R : GlobalPacket.PairFactors Γ.blocks) (h : R.Signs)
    (c : ℝ) (hc : 0 < c) : Γ.Factors where
  roots := R
  signs := h
  distinguished y := B.componentTrace x (Γ.atPlace.localization.full y.val)
  scale := c
  pos := hc

abbrev AuxTransfers := ∀ v, (Γ.aux v).table.Transfers.{u,v,w,i,g,r,o,a}

/-- Before applying local character relations the terms are given on the
transferred tests, with a common factor at the remaining places. -/
def TransferProduct (D : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    (c : ℝ) (f : (B.group x).IdentityTest) (t : Γ.Tests) (T : Γ.Cmp → ℂ) : Prop :=
  ∀ z, ∃ (d : ℂ) (p : Γ.V → ℂ),
    D.TransferValue x (Γ.atPlace.localization.full z.val) f d ∧
    (∀ v, (U v).TransferValue (Γ.aux v).key ((Γ.aux v).localization.full z.val) (t v) (p v)) ∧
    T z = d * ((c : ℂ) * ∏ v, p v)

end Globalization
end PacketTable

/-- Evaluate the separate transfer factors and identify the normalized origin. -/
def LateTransferValuesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (D : B.Transfers.{u,v,w,i,g,r,o,a}),
    D.PointECR1 x → D.PointECR2 x →
    (∀ y f d, D.TransferValue x y f d →
      d = B.componentTrace x (y + (B.P x).family.centralRelations.mkQ (B.P x).sArthur) f) ∧
    ∀ (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x) (R : GlobalPacket.PairFactors Γ.blocks)
      (h : R.Signs) (c : ℝ) (hc : 0 < c),
      let Z := Γ.transferFactors R h c hc
      (0 < x.G.degree → Z.distinguished 0 = B.arthurTrace x) ∧
      (D.PointMatched x (Z.distinguished 0) ↔
        ∀ f, ∃ d, D.TensorValue x (B.P x).sArthur f d) ∧
      ∀ U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a},
        (∀ v, (U v).PointECR1 (Γ.aux v).key ∧ (U v).PointECR2 (Γ.aux v).key) →
        ∀ f t T, Γ.TransferProduct D U c f t T → Γ.LocalValues Z f t T

end Langlands.Endoscopy.Classification
