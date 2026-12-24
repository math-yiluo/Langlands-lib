import Langlands.Endoscopy.Generic.FactorCalibration
import Langlands.Endoscopy.Generic.TableInduction
import Langlands.Endoscopy.Generic.ProductMultiplicity

/-! # A nonsingleton step with independent orbital data on the two factors -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n s t y

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
local instance factorStepCharZero : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
local instance factorStepTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance factorStepValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance factorStepIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- A table chart on each group and calibration on its realized coordinates. -/
def TableFactorInputs (F : PadicField.{0} p₀)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C}
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F.Carrier B.S P)
    (w' : WhittakerDatum F.Carrier X.G) {s₀ : A P.I}
    (Y : Factors.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a} F.Carrier B.S (P := P) s₀) : Prop :=
  ∃ (H : TableChart B X w') (J : TableChart B Y.pos Y.pos.w₀) (L : TableChart B Y.neg Y.neg.w₀),
    ∀ U V N, H.Realizes U → J.Realizes V → L.Realizes N →
      FactorCalibration.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
        F X w' Y U V N

/-- Total multiplicity one at every Whittaker datum on the connected group. -/
def ClassicalPacket.AllUnit {E : Type} [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} E S P) : Prop :=
  ∀ w' : WhittakerDatum E X.G, UnitMultiplicity w'.U w'.χ X.Q.π

/-- For a nonsingleton tempered source it suffices to know total multiplicity
one on each factor and an individual multiplicity bound on the source. -/
def FactorStepStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier B M) (x : M)
    (w' : WhittakerDatum F.Carrier (X.packet x).G),
    x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
    (X.packet x).FunctionalBound w' →
    (∀ s₀ : A (B.P x.val).I, ConnectedSign (B.P x.val) s₀ →
      (B.P x.val).family.centralRelations.mkQ s₀ ≠ 0 →
      ∃ (T : Transfer.{u,v,w,g,max g (r+1),a} B.S) (C : B.Choice T x.val s₀)
        (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
        (C.pos.key.G.Tempered C.pos.key.ψ → (X.packet ⟨_, hp⟩).AllUnit) ∧
        (C.neg.key.G.Tempered C.neg.key.ψ → (X.packet ⟨_, hn⟩).AllUnit) ∧
        ProductECR B ((X.packet x).full w') (B.endoscopic C) ∧
        ∀ A, TableFactorInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y}
          F B (X.packet x) w' (X.factors C hp hn A)) →
    (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic
