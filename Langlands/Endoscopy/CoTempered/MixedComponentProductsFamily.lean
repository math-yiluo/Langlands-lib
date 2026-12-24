import Langlands.Endoscopy.CoTempered.MixedInsertion
import Langlands.Endoscopy.CoTempered.JacquetProduct
import Langlands.Endoscopy.CoTempered.MixedMember
import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamily
import Langlands.Endoscopy.CoTempered.MixedMarked

/-! # The two ordered negative inductions for a mixed marked member -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR JacquetInsertion MixedStandard MixedMarked
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l h s y₁ z₁ f q j z₂
namespace MixedComponentProducts

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z d : Key K} {p : B.Presentation x} {N : p.Counts}
    {I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg p.residual y z d}
    (A : MixedComponentSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁} c C p N A.occ)

/-- Coordinates for the ordered product used in the inducing standard module. -/
def FamilyFirst : Prop :=
  Nonempty (JacquetProduct.{g,r,i,o,f,q,_,s} I.run.N c.inducingClass
    ⟨(B.P p.residual).group,(B.packet p.residual).label A.occ⟩ C.d (C.m-1) (steps C)
    c.X.D.inducing (StarMember.ofKey B p.residual A.occ)
    (M.pack.D 0 (NegativePacking.word (count C) (steps C+1))))

/-- The negative product starting at the ambient group has the chosen
smaller ambient member as tail. -/
def FamilySecond (X : StarData.{u,g,r,i,o}) (b : (B.packet x).Occ) : Prop :=
  ∃ P : Model.{g,r,l,z₂,j} S c.X.D.ambient.group (X.ambient.packet.label X.ambient.occ)
    (c.X.D.residual.packet.label c.X.D.residual.occ)
    (M.m.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b) M.b C.d (C.m-1) (steps C),
    Nonempty (JacquetProduct.{g,r,i,o,f,q,_,z₂} I.run.N c.ambientClass
      ⟨(B.P x).group,(B.packet x).label b⟩ C.d (C.m-1) (steps C)
      c.X.D.ambient X.ambient (P.Y 0))

end MixedComponentProducts
open MixedComponentProducts

/-- Both embeddings with their endpoint classes on the dual side. The
second is only needed for a distinct or shorter distinguished block. -/
def MixedComponentProductsFamilyStatement : Prop :=
  MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁} →
  MixedInsertionStatement.{g,r,l,z₂,j} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀},
    C.CaseC → ∀ {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z d : Key K} {p : B.Presentation x} {N : p.Counts}
    {I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg p.residual y z d}
    (A : MixedComponentSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁} c C p N A.occ)
    {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p}
    {b : N.Summand ((B.packet p.residual).label A.occ)} (H : StarMarked R S T N ⟨A.occ,b⟩),
    X.factors = M.factors → X.residual = c.X.D.residual → H.ρ = c.mark.ρ → H.hnt.m₀ = M.m →
    (c.mark.ρ = M.b → c.X.block = C.ρ) →
    FamilyFirst.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,f,q} A M →
    ∀ (amb : JacquetAmbient c I.T I.swap) (tgt : TableIrr B),
    I.run.U.symm tgt = ⟨(B.P x).group,(B.packet x).label (N.matchOcc ⟨A.occ,b⟩)⟩ →
    ((c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
      FamilySecond.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,f,q,j,z₂} A M X (N.matchOcc ⟨A.occ,b⟩)) →
    Embeds.{f,max (r+1) g v,q} (I.T.jac C.ρ) C.d (C.m-1) (steps C)
      (TableOcc.code I.swap.occ) ⟨(B.P y).group,I.F.quotient A.j⟩ ∧
    ((c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
      Embeds.{f,max (r+1) g v,q} (I.T.jac C.ρ) C.d (C.m-1) (steps C)
        (TableOcc.code (amb.dual c.y.2)) tgt)

#check MixedComponentProductsFamilyStatement
end Langlands.Endoscopy.CoTempered
