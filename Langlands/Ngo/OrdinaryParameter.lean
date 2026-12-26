import Langlands.Ngo.OrdinaryCup

/-! # The distinguished dual parameter and character of an ordinary pair -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open AlgebraicGeometry Multiplicative Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.algebra OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField fieldL algebraL galoisL closedL

/-- All transferred lattice charts give one fixed point, hence one ordinary
character. The corresponding completed test also has a parameter. -/
def OrdinaryParameterStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    (∃! ξ, P.IsParameter ξ) ∧
    (∀ p : P.Lift, Nonempty (P.J.LatticeChart (algebraBaseMap P.F P.s.L)
      (P.ambientFrame p).outer.s (P.ambientFrame p).toLift)) ∧
    (∀ ξ, P.IsParameter ξ → ∀ (p : P.Lift) (L : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
      (P.ambientFrame p).outer.s (P.ambientFrame p).toLift) (ν : P.D.Y),
      ξ.val (ofAdd (L.cochar ν)) = P.d.κ (ofAdd ν)) ∧
    (∃! χ, P.HasCharacter χ) ∧
    Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
    ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F, ∃ ξ', P.IsCompletedParameter e ξ'

end Langlands.Ngo
