import Langlands.Ngo.OrdinarySingleCount
import Langlands.Ngo.OrdinaryFrames
import Langlands.Ngo.OrdinaryParameter

/-! # A nonempty family of tests for the ordinary Lie comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open CategoryTheory AlgebraicGeometry MeasureTheory Multiplicative Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
private local instance : TopologicalSpace (rationalPoints P.J.group.toGrp) :=
  rationalPointTopology P.F P.J.group.X
private local instance : TopologicalSpace (rationalPoints P.K.group.toGrp) :=
  rationalPointTopology P.F P.K.group.X
private local instance : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
private local instance : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _

/-- One test at a matching Haar pair, on a disc with a complementary half
whose resultant is a nonzero power series of the intrinsic order. -/
def DiscTest (χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ) : Prop :=
  ∃ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group)
    (ht : dt.IsHaarMeasure) (hu : du.IsHaarMeasure),
    letI := ht
    letI := hu
    P.Matching dt du ∧
    ∃ (a : P.d.P.F.obj (op (Over.mk P.geometricDisc))) (T : Finset P.D.X)
      (h : IsComplementaryHalf P.D.datum P.d.H.datum T),
      P.resultant a h ≠ 0 ∧ (P.resultant a h).order = (P.exponent : ℕ∞) ∧
      (P.Comparison ↔ kappaLieIntegral P.s dt χ =
        (Nat.card P.k : ℂ) ^ (P.resultant a h).order.toNat * P.t.orbital du)

/-- A framed parameter, its character and its transport to the completed count,
with a single test of the source identity. -/
def HasSourceTest : Prop :=
  ∃ (p : P.Lift) (C : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
      (P.ambientFrame p).outer.s (P.ambientFrame p).toLift)
    (ξ : fixedDual (torusAction P.F P.s.L P.J.group))
    (χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ),
    (∀ ν, ξ.val (ofAdd (C.cochar ν)) = P.d.κ (ofAdd ν)) ∧
    (∀ x v, χ x = v ↔ HasTorusValue P.F P.s.L P.J.group ξ x v) ∧
    (∀ ψ, P.IsParameter ψ ↔ ψ = ξ) ∧
    (∀ χ', P.HasCharacter χ' ↔ χ' = χ) ∧
    (∃ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F, ∃ ξ', P.InClosure e ξ ξ' ∧
      ∀ f ψ, P.IsCompletedParameter f ψ ↔ ψ = ξ') ∧
    P.DiscTest χ

end OrdinaryPair

/-- Every ordinary pair has a test on actual source data. -/
def OrdinarySourceStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, P.HasSourceTest

end Langlands.Ngo
