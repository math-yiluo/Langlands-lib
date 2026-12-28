import Langlands.Endoscopy.Classification.AuxiliaryProducts
import Langlands.Endoscopy.Classification.IdentityTensor

/-! # The ordinary comparison over the fixed field of the global blocks -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
universe u v w i g r o a k l

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Globalization
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- The distinguished place is indexed by `none`. -/
def jointGroup : Option Γ.V → LocalGroup.{g}
  | none => B.group x
  | some v => Γ.pointGroup v

def jointPlace : Option Γ.V → FinitePlace Γ.E
  | none => Γ.place
  | some v => Γ.auxPlace v

def jointTest (f : (B.group x).IdentityTest) (t : Γ.Tests) : ∀ v, (Γ.jointGroup v).IdentityTest
  | none => f
  | some v => t v

/-- The ambient group is over the fixed field. The general linear blocks
and their component character are still over the original field. -/
structure FixedStage (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
  F : Type
  [field : Field F]
  [number : NumberField F]
  [alg : Algebra F Γ.E]
  fixed : ∀ z, Γ.c z = z ↔ z ∈ Set.range (algebraMap F Γ.E)
  place : Option Γ.V → FinitePlace F
  injective : Function.Injective place
  above : ∀ v, (Γ.jointPlace v).asIdeal.LiesOver (place v).asIdeal
  stage : HeckeStage F
  [affine : IsAffineHom stage.G.X.hom]
  [finiteType : LocallyOfFiniteType stage.G.X.hom]
  localPoints : ∀ v, PlaceGroupPoints F stage.G (.inr (place v)) ≃ₜ* (Γ.jointGroup v).identity.toSubgroup
  Y : Type l
  [group : Group Y]
  [meas : MeasurableSpace Y]
  tensor : IdentityTensor stage Γ.jointGroup Y
  local_eq : ∀ z v, (tensor.coordinates z).1 v = (localPoints v (Langlands.Global.AdelicGroupPoints.atPlace F stage.G (.inr (place v)) z)).val
  [regular : ∀ v, (Γ.jointGroup v).haar.Regular]
  [right : ∀ v, (Γ.jointGroup v).haar.IsMulRightInvariant]
  [sigma : ∀ v, SigmaFinite (Γ.jointGroup v).haar]
  discrete : HeckeDiscrete stage
  Q : Type k
  q : ↥(stage.U.CA stage.D) → Q
  radius : ℝ
  classValue : Q
  trace : stage.D.space →ₗ[ℂ] ℂ
  isTrace : discrete.IsTrace q radius classValue trace
  rows : Γ.Rows
  factors : Γ.Factors
  matched : (Γ.fibre (D := D) (Γ.packetSlice factors)).Matched
  compared : Γ.PacketIdentity factors (fun f t => trace (tensor.test (Γ.jointTest f t)))

attribute [instance] FixedStage.field FixedStage.number FixedStage.alg FixedStage.affine
  FixedStage.finiteType FixedStage.group FixedStage.meas

end PacketTable.Globalization

/-- Prior input over the fixed field with the joint product tests. -/
def LocalSystem.FixedPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ),
      Nonempty (Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} (L.transfer G.extension))

/-- At every index, the restricted fixed-field comparison yields the square
input after the local relations. The remaining local hypotheses are separate. -/
def FixedPacketComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W)),
    let A := L.componentClaims (L.squareComparisons.{u,v,w,i,g,r,o,a,o,g} C)
    A.AllParameters G → L.FixedPrior.{u,v,w,i,g,r,o,a,k,l} G →
      A.unitarityInput G ∧
      ((∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) → A.UnitaryStage G)

end Langlands.Endoscopy.Classification
