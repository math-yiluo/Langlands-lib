import Langlands.Endoscopy.CoTempered.StarJointSteps
import Langlands.Endoscopy.CoTempered.StarPowerTable
import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.InitialBranch

/-! # Induction on the actual packetwise powers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
open Langlands.LocalFactor.CommonClosureWeilDeligne Packet ECR InitialLanglands
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

set_option maxHeartbeats 4000000

section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c}

local notation "B₀" => L.table G.extension

/-- Bounded initial data with the chosen negative models and induction
operators on the same codes as the positive Jacquet table. -/
structure StarPowerInitial (H : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z) (P : c.X.Parabolics) where
  N : W → ℕ → Module.End ℕ (TableIrr B₀ →₀ ℕ)
  I : W → Module.End ℕ (TableIrr B₀ →₀ ℕ)
  Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
    (tableDualCode H.D.dual H.D.occ) N c.X.dim c.X.φ₀
  parabolics : HEq Y.C P
  moves : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
          InitialMoves.Inputs S Z.Z.f Y.N
  bounded : InitialBranch.Inputs.{g,r,i,o,w,t,v,k,l,h,j,p,z} S Z.Z.f H.T H.perm N I
  line : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) → ¬Even c.X.D.b →
    (c.X.block,1) ∉ c.X.φ₀ → InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} H.T I c.X.block
  zero : ∀ b, (b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
    (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
    (b,1) ∉ c.X.φ₀) → AubertDerivative H.perm (N b 1) (H.T.jac b 1)
  gaps : ∀ b, (b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
    (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
    (∀ d, (b,d) ∉ c.X.φ₀)) → AubertDerivative H.perm (I b) (I b) ∧
      InitialRankOne H.T.system H.T.spectrum.code H.perm.symm b (H.T.jac b 1) (I b)

end

/-- Geometric models and the four branches for the same actual table. -/
def StarPowerModels {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W,
      Nonempty (StarPowerGeometry.{t,v,k,i,g,max g r,o,w,u,z₂} (F := c.X.D.factors)
        J G.degree Z.M c.blocks.basis) ∧
      ∀ H : StarPowerRow (L := L) (G := G) (A := A) c U Z, J.Actual H.T.jac →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → Nonempty (StarPowerInitial.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} H P)) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} L (G := G) c P H.T H.D ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

/-- Produce the induction steps used by the bounded scalar application. -/
def StarPowerStepsStatement : Prop :=
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  StarPowerRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s} →
  StarPowerTableStatement.{t,v,k,i,g,max g r,o,a,w,u,z₂} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} →
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h,j,p} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G →
    StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    StarPowerModels.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,h,j,p,z,z₂}
      R G F (StarBounded.family U) W →
    Nonempty (StarPacketSteps.{u,g,max g r,i,o,w,t,v,k,a,l,max o t}
      (R.ops G.extension) S W (starScope R G (F.domain (R.ops G.extension))))

end Langlands.Endoscopy.CoTempered
