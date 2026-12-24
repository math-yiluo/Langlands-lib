import Langlands.Endoscopy.CoTempered.MixedScalar
import Langlands.Endoscopy.CoTempered.MixedOrdinary
import Langlands.Endoscopy.CoTempered.MixedComponentLiftFamily
import Langlands.Endoscopy.CoTempered.SwapGeometry

/-! # The scalar equation for a mixed chain in a fixed family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁
namespace MixedComponentScalar
open MixedScalar

variable {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀)

variable {L c C} {names : MixedKeys.Names c}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl))
    (N : P.p.Counts) (H : P.q.Counts) {z : Key K} (p : (L.table K).Presentation z) (Z : p.Counts)

/-- Comparison of standard modules before any member or scalar is selected.
The two diagonal parameters are tempered. -/
structure FamilyRow where
  J : MixedAubert.Comparison P.p N P.q H
  d : Key K
  e : Key K
  groupD : d.G = P.q.residual.G
  groupE : e.G = P.y.G
  diagD : d.G.Tempered d.ψ
  diagE : e.G.Tempered e.ψ
  I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
    P.p.residual P.q.residual p.residual d
  family : MixedHead.Family (L.table K) z P.y
  U : MixedHead.Comparison z P.y e (L.transfer K)
    { (MixedShift.replacement c.X C id rfl rfl).blocks with base :=
      (MixedShift.replacement c.X C id rfl rfl).blocks.extend (MixedShift.replacement c.X C id rfl rfl).blocks.base } family
  modules : MixedRealization.Data (L.ops K) P.q p Z d (MixedShift.replacement c.X C id rfl rfl).blocks I.F I.Q family
  outside : ∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param I.T.L I.swap.occ →
    I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0

variable {P N H p Z}

set_option maxHeartbeats 2400000 in
/-- Equip the row with packet realizations and the finite normalizer action. -/
def FamilyRow.models (R : FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H p Z)
    (inner : (L.ops K).Realizes p Z) (dual : (L.ops K).Realizes P.q H)
    (order : MixedFiniteAction (L.ops K) P.p) (td : (L.table K).TemperedMembers R.d)
    (te : (L.table K).TemperedMembers R.e) :
    StarMixedModels (L.ops K) P.p N P.q H p Z (MixedShift.replacement c.X C id rfl rfl).blocks :=
  ⟨P.group,R.J,R.I.F,R.family,R.d,R.e,R.groupD,R.groupE,R.I.Q,R.U,R.modules,td,te,inner,dual,order⟩

variable (L c C)

set_option maxHeartbeats 3600000 in
/-- The comparison hypotheses are imposed at realizations of the smaller
inductions. They do not specify counts, an occurrence or a scalar. -/
def FamilyModels : Prop :=
  ∃ A : Coordinates L c C,
    ∀ (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
      (N : P.p.Counts) (H : P.q.Counts), (L.ops K).Realizes P.p N →
      ∀ dual : (L.ops K).Realizes P.q H,
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b ∧
    PacketCoordinates.Normalized (L.ops K) P.p ∧
    ∃ (z : Key K) (p : (L.table K).Presentation z), z.G.degree ≤ P.x.G.degree ∧
    ∀ (Z : p.Counts) (inner : (L.ops K).Realizes p Z),
    ∃ R : FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H p Z,
    ∀ order td te,
      let D := R.models inner dual order td te
      MixedComponentLift.FamilyOrders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N D R.I A.b
        (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A) ∧
      MixedComponentLift.FamilyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
        P N D R.I A.b
        (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)

end MixedComponentScalar

/-- The mixed branch supplies both the induction lift and the original scalar equation. -/
def MixedComponentScalarFamilyStatement : Prop :=
  MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul} →
  StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC → L.PacketInput c.key.G → L.ComponentTemperedInput c.key.G →
    MixedPlane.BinaryTempered V → MixedPlane.BinaryBound (L.table K) →
    StandardRange (L.table K) → BlockTraceCatalog (L.table K) →
    MixedComponentScalar.FamilyModels.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} L c C →
    Nonempty (StarLiftC.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁} L c C) ∧
      c.X.D.Equation

#check MixedComponentScalarFamilyStatement
end Langlands.Endoscopy.CoTempered
