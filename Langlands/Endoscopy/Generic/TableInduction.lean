import Langlands.Endoscopy.Generic.TableComparison
import Langlands.Endoscopy.Generic.ClassicalInduction
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Classical induction on a domain of local parameter keys -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Packet ECR ClassicalPacket
universe u v w i g r o j b h z e a m p k l n q t y

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}

/-- The normalized sum at component zero on the full test space. Only its
values on tests supported on the identity component will be used. -/
def tableStable (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) : Distribution (B.Y.group P.group).X :=
  ((↑(B.C.kind P.group).index : ℂ)⁻¹) • ∑ d : L.Occ,
    L.pairing d (P.family.centralRelations.mkQ (0 + P.sArthur)) •
      (B.Y.group P.group).theta (L.label d)

/-- Transfer of the product of the stable distributions on arbitrary
matching tests supported on the product of the identity components. -/
def ProductECR (B : PacketTable.{u,v,w,i,g,r,o} K) {P : ECR.Parameter.{u,v,w,i} B.C}
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) {s : A P.I}
    (D : Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s) : Prop :=
  ∀ f, B.S.Support P s f →
    ∀ φ : SchwartzBruhat ((B.Y.group D.split.pos.param.group).X × (B.Y.group D.split.neg.param.group).X),
      (∀ x ∈ Function.support φ, x.1 ∈ (B.Y.group D.split.pos.param.group).identity ∧
        x.2 ∈ (B.Y.group D.split.neg.param.group).identity) →
      D.transfer.matching _ _ _ D.xi f φ →
      Distribution.tensor (tableStable B _ D.posPacket) (tableStable B _ D.negPacket) φ =
        B.S.distribution P L s f

/-- The connected packets over a specified set of table keys. -/
structure TablePackets (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K)) where
  packet : ∀ x : M, ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x.val)
  presents : ∀ x : M, B.Presents x.val
  base : ∀ x : M, (packet x).full (packet x).w₀ = B.packet x.val

namespace TablePackets
variable {M : Set (Key K)} (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)
  {x : Key K} {Z : Multiset B.C.Block} {s : A (B.P x).I}
  {T : Transfer.{u,v,w,g,max g (r+1),a} B.S}

/-- Transport a packet at the actual key of a side along its parameter equality. -/
def side (d : B.Side x Z) (hd : d.key ∈ M) :
    ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S d.factor.param :=
  d.eq ▸ X.packet ⟨d.key, hd⟩

/-- The split uses the prescribed twists, transfer and embedding, with the
same connected packets that occur at the two smaller keys. -/
def factors (D : B.Choice T x s) (hp : D.pos.key ∈ M) (hn : D.neg.key ∈ M)
    (A : ProductData (X.side D.pos hp) (X.side D.neg hn)) :
    Factors.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a} F B.S (P := B.P x) s where
  split := ⟨D.pos.factor, D.neg.factor⟩
  pos := X.side D.pos hp
  neg := X.side D.neg hn
  transfer := T
  xi := D.xi
  induced := D.induced
  tensor := A
end TablePackets

/-- Nonarchimedean genericity on a domain closed under the indicated splits,
with principal data at singletons and product transfer at larger packets. -/
def TableInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (M : Set (Key K))
    (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M),
    (∀ x : M, x.val.G.Tempered x.val.ψ → Fintype.card (X.packet x).Q.I = 1 → ∀ w',
      Subsingleton (X.packet x).G ∨ ∃ L : PacketTable.PrincipalData.{u,v,w,i,g,r,o,a} B x.val,
        PrincipalInput.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,g,t,y} (X.packet x) w' (B.principal L) ∧
        ECR1Statement ((X.packet x).full w') (B.principal L)) →
    (∀ x : M, x.val.G.Tempered x.val.ψ → 1 < Fintype.card (X.packet x).Q.I →
      ∀ (w' : WhittakerDatum F (X.packet x).G) (s : A (B.P x.val).I), ConnectedSign (B.P x.val) s →
        (B.P x.val).family.centralRelations.mkQ s ≠ 0 →
      ∃ (T : Transfer.{u,v,w,g,max g (r+1),a} B.S) (D : B.Choice T x.val s)
        (hp : D.pos.key ∈ M) (hn : D.neg.key ∈ M),
        ProductECR B ((X.packet x).full w') (B.endoscopic D) ∧
        ∀ A, TableGerms.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} B (X.packet x) w' (X.factors D hp hn A)) →
    ∀ x : M, x.val.G.Tempered x.val.ψ → ∀ w', (X.packet x).GenericAt w'

end Langlands.Endoscopy.Generic
