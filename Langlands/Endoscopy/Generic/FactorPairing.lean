import Langlands.Endoscopy.Generic.FactorStep
import Langlands.Endoscopy.Generic.PrincipalCalibration

/-! # The connected pairing at a tempered key from principal and endoscopic tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p k y l q t d f c n s τ α β γ

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
local instance factorPairingCharZero : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
local instance factorPairingTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance factorPairingValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance factorPairingIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- The principal test gives the singleton case and the multiplicity bounds.
Only the nonsingleton case requires ordered proper factorizations. -/
def FactorPairingStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier B M) (x : M)
    (w' : WhittakerDatum F.Carrier (X.packet x).G),
    x.val.G.Tempered x.val.ψ → D.ECR1 x.val →
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} B D x.val (X.packet x) w' →
    (1 < Fintype.card (X.packet x).Q.I →
      ∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 →
      let C := D.choice x.val s₀
      ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
        D.ECR1 C.pos.key ∧ D.ECR1 C.neg.key ∧
        (∀ wp, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.pos.key (X.packet ⟨_, hp⟩) wp) ∧
        (∀ wn, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.neg.key (X.packet ⟨_, hn⟩) wn) ∧
        ProductECR B ((X.packet x).full w') (D.E x.val s₀) ∧
        ∀ A, TableFactorInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,t,d,f,c,n,s,τ,α,β,γ}
          F B (X.packet x) w' (X.factors C hp hn A)) →
    UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic
