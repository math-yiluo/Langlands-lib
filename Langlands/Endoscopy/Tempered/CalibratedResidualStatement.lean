import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.Generic.TablePairing

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Generic
open scoped Classical

universe u v w i g r o j b h z e a m p k y l q t d f c n s τ

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

set_option maxHeartbeats 3500000 in
/-- Obtain residual packet selection, multiplicity bounds and matching on
the same ordered cuts using only strictly smaller character relations. -/
def CalibratedResidualStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,r,o,a} →
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (L : B.Presentation x),
    let y₀ := L.residual
    0 < L.t → B.Presents x → x.G.Tempered x.ψ →
    (∀ z : Key K, z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR1 z) →
    (∀ z : Key K, z.G = y₀.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
    (∀ c, B.C.dim (B.C.dualConj c) = B.C.dim c) →
    ∀ (Y : ∀ s, D.OrderedCuts y₀ s), (∀ s, OrderedResidual.Geometry (Y s)) →
    ∀ (M : Set (Key K)) (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier B M)
      (hy : y₀ ∈ M),
    let Z := X.packet ⟨y₀,hy⟩
    ∀ (w' : WhittakerDatum F.Carrier Z.G) (H : TableChart B Z w')
      (occ : (B.packet y₀).Occ ≃ (Z.full w').Occ),
    (∀ u, (Z.full w').label (occ u) = (B.packet y₀).label u) →
    (∀ u v, (Z.full w').pairing (occ u) ((Z.labels w').q v) =
      (B.packet y₀).pairing u ((Z.labels w').q v)) →
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} B D y₀ Z w' →
    (∀ s₀ : A (B.P y₀).I, ConnectedSign (B.P y₀) s₀ →
      (B.P y₀).family.centralRelations.mkQ s₀ ≠ 0 →
      let C := D.choice y₀ s₀
      ∃ (hp : C.pos.key ∈ M) (hn : C.neg.key ∈ M),
        (∀ wp, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.pos.key (X.packet ⟨_,hp⟩) wp) ∧
        (∀ wn, PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q}
          B D C.neg.key (X.packet ⟨_,hn⟩) wn) ∧
        ∀ A, let T := X.factors C hp hn A
             ∃ (H₀ : TableChart B Z w') (J : TableChart B T.pos T.pos.w₀)
               (K₀ : TableChart B T.neg T.neg.w₀),
               ∀ U V N, H₀.Realizes U → J.Realizes V → K₀.Realizes N →
               SplitCalibration.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,t,d,f,c,n,s,τ}
                 F Z w' T U V N) →
    (B.C.kind (B.P y₀).group = .evenO → ∃ t : Z.G, ∀ u : w'.U,
      ∃ v : w'.U, t * H.c u.val = v.val * t ∧ w'.χ v = w'.χ u) →
    ∀ (N : Subgroup (B.group y₀).X) (ψ : N →* ℂˣ) (p : w'.U ≃* N),
    (∀ u, (p u).val = (H.β u.val).val) → (∀ u, ψ (p u) = w'.χ u) →
    (∀ s, ProductECR B (B.packet y₀) (D.E y₀ s) ∧ OrderedResidual.Result (Y s)) ∧
    (∃ hn : N ≤ residualGroup B y₀, ResidualSelection.{u,v,w,i,g,r,o,o,0,j} B y₀ N ψ hn) ∧
    ∀ (hn : N ≤ residualGroup B y₀) (d : (B.packet y₀).Occ)
      (V : Type r) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (residualGroup B y₀) V),
    ρ.IsIrreducible → ∀ f : ρ.IntertwiningMap (residualRep B y₀ d), Function.Injective f →
      Outer.AtMostOne (N.subgroupOf (residualGroup B y₀))
        (ψ.comp (Subgroup.subgroupOfEquivOfLe hn).toMonoidHom) ρ

end Langlands.Endoscopy.Tempered

#check Langlands.Endoscopy.Tempered.CalibratedResidualStatement
