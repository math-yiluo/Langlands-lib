import Langlands.Ngo.OrdinaryInertia
import Langlands.Ngo.OrdinaryCup

/-! # The ordinary parameter in a transferred geometric chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.algebra OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField fieldL algebraL
  finite_weylGroup

/-- Recognition of the transported fixed dual point in any single geometric
chart, for any identification of the two separable closures. -/
def OrdinaryChartParameterStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y}) (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
    (ξ : fixedDual (torusAction P.F (SeparableClosure P.F) P.J.group))
    (p : P.GeometricLift) (C : P.GeometricChart p),
    P.IsCompletedParameter e ξ ↔ ∀ y, ξ.val (ofAdd (C.cochar y)) = P.d.κ (ofAdd y)

end Langlands.Ngo
