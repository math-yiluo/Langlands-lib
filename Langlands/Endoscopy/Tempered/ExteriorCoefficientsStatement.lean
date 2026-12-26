import Langlands.Endoscopy.Tempered.ExteriorDetectionStatement
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.TableInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Generic Outer
open scoped Classical

universe u v w i g r o a j b h z e m t k y l q

/-- The base Whittaker datum of a factor chart maps to the specified
symplectic matrix datum under the chart isomorphism. -/
def SymplecticChart {F : Type g} [NontriviallyNormedField F]
    {E : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) {Q : ECR.Parameter.{u,v,w,i} B.C}
    (Z : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} E B.S Q)
    {n : ℕ} (ι : (B.Y.group Q.group).X ≃* SplitBC.points .sp n F) (ψ : AddChar F ℂ) : Prop :=
  let N := (SplitBC.unipotent .sp n F).comap ι.toMonoidHom
  let χ := (SplitBC.whittaker .sp n ψ).comp (ι.toMonoidHom.subgroupComap _)
  ∃ (H : TableChart B Z Z.w₀) (p : Z.w₀.U ≃* N),
    (∀ u, (p u).val = (H.β u.val).val) ∧ ∀ u, χ (p u) = Z.w₀.χ u

set_option maxHeartbeats 3000000 in
/-- Recover both ordinary generic occurrences and the action on the outer
Whittaker lines using principal calibration at strictly smaller keys. -/
def ExteriorCoefficientsStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) [MeasureTheory.Measure.IsMulRightInvariant (B.group x).haar]
    {p n : ℕ} {d : Fˣ} (M : Realization B x D s p n d) (O : M.OrbitalData)
    (P : M.Descent) (ψ : AddChar F ℂ) (ϖ : Fˣ),
    Normalized F → Continuous ψ → ψ ≠ 1 → ‖ϖ.val‖ < 1 →
    EvenIndex x.G (p+n) d → B.Paired x → x.G.Tempered x.ψ → B.TemperedMembers x →
    (B.packet x).MultiplicityFree → B.EvenAction x → s ∉ (B.P x).family.plus →
    B.index (D.E x s).split.pos.param.group = .sp p →
    B.index (D.E x s).split.neg.param.group = .sp n →
    (∀ z : Key (none : Option (Quadratic W)), z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR1 z) →
    ∀ (I : Set (Key (none : Option (Quadratic W))))
      (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} E B I),
    let C := D.choice x s
    ∀ (hp : C.pos.key ∈ I) (hn : C.neg.key ∈ I),
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,t,k,y,l,q} B D C.pos.key
      (X.packet ⟨_,hp⟩) (X.packet ⟨_,hp⟩).w₀ →
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,t,k,y,l,q} B D C.neg.key
      (X.packet ⟨_,hn⟩) (X.packet ⟨_,hn⟩).w₀ →
    SymplecticChart B (X.side C.pos hp) M.pos ψ →
    SymplecticChart B (X.side C.neg hn) M.neg ψ →
    P.E.Expands P.B.nil (evaluates (L := positiveGroup B x D s) (D.E x s).posPacket.label)
      (fun j => indicator (H := positiveGroup B x D s) M.pos ψ ((D.E x s).posPacket.label j)) →
    P.G.Expands P.C.nil (evaluates (L := negativeGroup B x D s) (D.E x s).negPacket.label)
      (fun j => indicator (H := negativeGroup B x D s) M.neg ψ ((D.E x s).negPacket.label j)) →
    RealizesMatching (B := B) (x := x) (D := D) (s := s) O →
    P.Geometric ϖ → P.SplitComparison O → P.LieTransfer ϖ → P.LocalLifts O ψ ϖ →
    M.CompactApproximation.{g,r} P ψ →
    (∀ (h : M.radical ≤ residualGroup B x) (b : (B.packet x).Occ),
      Representation.IsIrreducible (residualRep B x b) →
        AtMostOne (M.radical.subgroupOf (residualGroup B x))
          ((M.character ψ).comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) (residualRep B x b)) →
    OrdinaryCoefficients (B := B) (x := x) (D := D) (s := s) P ψ ∧
    DetectsOuterGeneric B x D s M.epsilon M.radical (M.character ψ)

end Langlands.Endoscopy.Tempered

#check Langlands.Endoscopy.Tempered.SymplecticChart
#check Langlands.Endoscopy.Tempered.ExteriorCoefficientsStatement
