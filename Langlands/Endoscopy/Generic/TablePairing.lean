import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.CalibratedSplit
import Langlands.Endoscopy.Generic.TableInduction

/-! # The component pairing from principal comparisons at the two factors -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p k y l q t d f c n s τ

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
local instance tablePairingCharZero : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
local instance tablePairingTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance tablePairingValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance tablePairingIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- One application of product transfer at each nonzero connected sign class.
The factors have principal data only. -/
def TablePairingStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier B M) (x : M)
    (w' : WhittakerDatum F.Carrier (X.packet x).G),
    x.val.G.Tempered x.val.ψ → D.ECR1 x.val →
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} B D x.val (X.packet x) w' →
    (∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 →
      let C := D.choice x.val s₀
      ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
        D.ECR1 C.pos.key ∧ D.ECR1 C.neg.key ∧
        (∀ wp, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.pos.key (X.packet ⟨_, hp⟩) wp) ∧
        (∀ wn, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.neg.key (X.packet ⟨_, hn⟩) wn) ∧
        ProductECR B ((X.packet x).full w') (D.E x.val s₀) ∧
        ∀ A, let Y := X.factors C hp hn A
             ∃ (H : TableChart B (X.packet x) w') (J : TableChart B Y.pos Y.pos.w₀)
               (L : TableChart B Y.neg Y.neg.w₀),
               ∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
               SplitCalibration.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,t,d,f,c,n,s,τ}
                 F (X.packet x) w' Y U V N) →
    UnitMultiplicity w'.U w'.χ (X.packet x).Q.π ∧ (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TablePairingStatement
