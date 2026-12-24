import Langlands.Endoscopy.CoTempered.StarPowerSteps
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # Jacquet powers with temperedness on the identity component -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
namespace StarComponentPower
section
open Langlands.Endoscopy.Classification Parameter PacketCoordinates PacketTable.AubertFamily
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a l s

set_option maxHeartbeats 2000000 in
/-- Choose labels and match any table with those labels and the previous
power property, retaining the given operators. -/
def Row : Prop :=
  StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ {W : Type w} [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (F.domain (R.ops G.extension))), Function.Surjective c.blocks.basis →
      ∃ Z : StarRowLabels (L := R) (G := G) (A := F) c,
        ∀ T : JacquetTable (R.table G.extension) W, T.L = Z.M → T.Previous →
          ∃ H : StarPowerRow (L := R) (G := G) (A := F) c (StarBounded.family U) Z, H.T = T

end

section
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe t v k i g r o a w u z

/-- Construct a table of actual multiplicities, with full and previous
powers, on the restriction to the ambient degree. -/
def Table : Prop :=
  StarPowerLemmas.{t,v,k,i,g,r,o,a,w,u} →
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G → StarSpectral.InRange (L.transfer K) G.degree →
    let B := (StarBounded.cut G.degree L).table K
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
      {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W)
      (D : TableJacquetData B E W), BlockTraceCatalog B →
    (∀ x : Key K, x.G.Tempered x.ψ → ∃ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    StarPowerGeometry.{t,v,k,i,g,r,o,w,u,z} (F := F) D G.degree M basis →
    ∃ T : JacquetTable B W, T.L = M ∧ D.Actual T.jac ∧ T.Previous

end

section
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
open Langlands.LocalFactor.CommonClosureWeilDeligne Packet ECR InitialLanglands
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

/-- Produce the induction steps used by the bounded scalar application. -/
def Steps : Prop :=
  StarJointLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁} →
  StarPowerLemmas.{t,v,k,i,g,max g r,o,a,w,u} →
  InitialBranchStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} →
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h,j,p} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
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

end

end StarComponentPower

open StarComponentPower
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

/-- Row matching, the actual Jacquet table and the scalar induction steps
for the component version of the tempered packet theorem. -/
def StarComponentPowerStatement : Prop :=
  Row.{u,g,r,i,o,w,t,v,k,a,l,s} ∧ Table.{t,v,k,i,g,max g r,o,a,w,u,z₂} ∧
  Steps.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h,j,p,z,z₂}

end Langlands.Endoscopy.CoTempered
