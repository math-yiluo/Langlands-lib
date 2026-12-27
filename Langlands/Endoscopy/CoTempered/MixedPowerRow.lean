import Langlands.Endoscopy.CoTempered.MixedHeadComparison
import Langlands.Endoscopy.CoTempered.MixedLeviFibers
import Langlands.Endoscopy.CoTempered.MixedOrderField

/-! # Case (4c) on a common field row of the scalar induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter Parameter.LocalKind MixedPlane PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l s h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n s₂
set_option maxHeartbeats 9000000
namespace MixedPowerRow

/-- General implications for the coordinates, the two comparisons, the
extension tests, and the final component calculation. -/
structure Lemmas : Prop where
  field : MixedOrderFieldStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,y₁,z₁,f}
  orders : MixedOrderField.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,s,h,y₁,z₁,f}
  compare : MixedHeadComparisonStatement.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,u,s₂}
  rows : MixedHead.ComparisonLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,u,s₂}
  fibers : MixedLeviFibersStatement.{t,v,k,i,g,max g r,o,a}
  assemble : MixedComponentComparisonRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,u}
  lift : MixedComponentLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
  steps : MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul}
  caseC : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁}
  plane : ComponentStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul}
  parameter : BinaryParameterStatement.{t}
  table : BinaryTableStatement.{t,v,k,i,g,max g r,o,a}
  split : BinaryPairingStatement.{g,max g r,i,o}
  tensor : TensorRangeStatement.{t,v,k,i,g,max g r,o,u}

/-- The smaller Levi tests and comparison models for coordinates compatible
with the tensor catalog and the basis of the given row. -/
def Models {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) : Prop :=
  letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W, J.Actual H.T.jac ∧
    ∀ D : MixedScalar.Coordinates L c C,
      @MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L G.extension Λ S W _
        (starScope L G (A.domain (L.ops G.extension))) c C D = c.blocks.weilFamily.rep →
      (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) → MixedKeys.TensorTraces c D.names.block → D.names.flip = M.exchange →
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) →
      ∀ P : MixedKeys.Pair c D.names (MixedShift.replacement c.X C id rfl rfl),
        SignedData (L.ops G.extension) P.p ∧ MixedLeviInvolutions (L.ops G.extension) P.p ∧
        ∃ Ω : MixedTail.Scope H.T.spectrum,
          MixedHead.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,u,s₂}
            (T := H.T) (A := D) P J Ω c.blocks.weilFamily
end MixedPowerRow

/-- Apply the mixed induction step on an actual Jacquet table in the
common field. Only case (4c) of the chain is used. -/
def MixedPowerRowStatement : Prop :=
  MixedPowerRow.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {e : ReciprocityCandidate F}
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (M : (L.table G.extension).TensorCatalog A.M.rep),
    L.PacketInput G → L.ComponentTemperedInput G → U.Assigned →
    StarCuspidalTrace U.J A.P S A.E.segment → A.E.Indexed → (∀ b, BoundedOnWeil (A.E.weil b)) →
    (∀ b, (L.table G.extension).C.arthurDim b = 1 → ∃ d, A.M.Swapped b d) →
    PacketCoordinates (L.table G.extension) → PacketTable.SemisimpleParameters G.extension →
    (L.table G.extension).OrdinaryDeterminants → BinaryInput F e L → BinaryBound (L.table G.extension) →
    (L.table G.extension).TrivialEndpoint →
    ∀ {W : Type w} [DecidableEq W]
      (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension))))
      (Z : StarRowLabels (L := L) (G := G) (A := A) c) (H : StarPowerRow c U Z)
      (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    MixedPowerRow.Models.{u,g,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂} M H C →
    StarPacketMixed (L.ops G.extension) c.X ∧ c.X.D.Equation

#check MixedPowerRowStatement
end Langlands.Endoscopy.CoTempered
