import Langlands.Endoscopy.Classification.FixedPacketComparison
import Langlands.Endoscopy.Classification.PointPacketFactors
import Langlands.Endoscopy.Classification.LateStableEvaluation
import Langlands.Endoscopy.Classification.LocalAubertRange

/-! # From individual stable values to the fixed-field packet identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
namespace Langlands.Endoscopy.Classification
universe u v w i g r o a l d b m n

variable {W : Type u} [Group W] [TopologicalSpace W]
namespace PacketTable.Globalization
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- Factorization of an individual term at an unshifted component. -/
def LocalValues (Z : Γ.Factors) (f : (B.group x).IdentityTest) (t : Γ.Tests)
    (T : Γ.Cmp → ℂ) : Prop :=
  ∀ z b, Γ.Lifts z b →
    (∀ v, (Γ.aux v).table.S.Support ((Γ.aux v).table.P (Γ.aux v).key) (b v) (t v).val) →
    T z = Z.distinguished (Late.arthur Γ.blocks x.G.kind + z) f *
      ((Z.scale : ℂ) * Γ.pointTerms b t)

/-- Stable multiplicities at the principal and smaller data separately, and
an ordinary elliptic evaluation at the class of the globalized blocks. -/
structure StableStage (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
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
  rows : Γ.Rows
  factors : Γ.Factors
  endpoint : B.TrivialEndpoint
  matched : D.PointMatched x (factors.distinguished 0)
  odd : Late.OddPairs factors.roots
  A : CuspidalData.{d}
  ambient : HeckeStage F
  P : HeckeParameter ambient Γ.E A x.G.degree
  j : Late.CuspidalEmbedding Γ.c A
  J : Type b
  system : HeckeSystem stage J
  q : ↥(stage.U.CA stage.D) → ambient.U.CA ambient.D
  C : ℝ → stage.U.ClassParts stage.D
  C' : ℝ → system.Classes
  special : system.Specializes P q C C'
  evaluation : Late.Evaluation P discrete system q C C' (j.parameter Γ.blocks Γ.degree)
  products : ∀ f t, ∃ (S : Finset (FinitePlace F)) (u : stage.Level S) (y : system.Tests)
      (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind system S) (T : Γ.Cmp → ℂ),
    stage.V ⊆ S ∧ includeLevel u = tensor.test (Γ.jointTest f t) ∧ system.Matching S u y ∧
    L.Values factors.roots factors.signs y
      (fun e => system.contribution P q C' (j.parameter Γ.blocks Γ.degree) e (y e)) T ∧
    Γ.LocalValues factors f t T

attribute [instance] StableStage.field StableStage.number StableStage.alg StableStage.affine
  StableStage.finiteType StableStage.group StableStage.meas

variable {D : B.Transfers.{u,v,w,i,g,r,o,a}}

def StableStage.value (S : Γ.StableStage.{u,v,w,i,g,r,o,a,l,d,b,m,n} D)
    (f : (B.group x).IdentityTest) (t : Γ.Tests) : ℂ :=
  S.P.form S.q S.C (S.j.parameter Γ.blocks Γ.degree) (S.tensor.test (Γ.jointTest f t))

end PacketTable.Globalization

def LocalSystem.StablePrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ),
      Nonempty (Γ.StableStage.{u,v,w,i,g,r,o,a,l,d,b,m,n} (L.transfer G.extension))

/-- The stable evaluation yields the packet identity on the specified tests
and the earlier comparison for the row transfer at each required parameter. -/
def StablePacketComparisonStatement : Prop :=
  LateStableEvaluationStatement.{u,v,w,i,g,r,o,d,b,m,n} →
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x) {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (S : Γ.StableStage.{u,v,w,i,g,r,o,a,l,d,b,m,n} D), 0 < x.G.degree →
    Γ.PacketIdentity S.factors (S.value Γ) ∧ Nonempty (Γ.FixedStage.{u,v,w,i,g,r,o,a,0,l} D.row)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.StablePrior.{u,v,w,i,g,r,o,a,l,d,b,m,n} G →
      L.row.FixedPrior.{u,v,w,i,g,r,o,a,0,l} G

end Langlands.Endoscopy.Classification
