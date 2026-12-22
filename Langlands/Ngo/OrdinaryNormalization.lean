import Langlands.Ngo.OrdinaryResultant

/-! # Testing the ordinary fundamental lemma at a single Haar normalization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

/-- Each ambient centralizer Haar measure has a unique matching Haar measure.
For any such pair the intrinsic exponent and this one normalization suffice. -/
def OrdinaryNormalizationStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
    letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
    letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
    letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
    ∀ (dt : pointMeasure P.J.group) [dt.IsHaarMeasure],
    (∃! du : pointMeasure P.K.group, du.IsHaarMeasure ∧ P.Matching dt du) ∧
    ∀ (du : pointMeasure P.K.group) [du.IsHaarMeasure], P.Matching dt du →
    (P.Comparison ↔ ∀ χ, P.HasCharacter χ → kappaLieIntegral P.s dt χ =
      (Nat.card P.k : ℂ) ^ P.exponent * P.t.orbital du)

end Langlands.Ngo
