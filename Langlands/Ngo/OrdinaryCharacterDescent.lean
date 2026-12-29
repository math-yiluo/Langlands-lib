import Langlands.Ngo.OrdinaryFullCount
import Langlands.Ngo.OrdinaryChartParameter
import Langlands.Ngo.KostantCentralRepresentatives

/-! # Integral character descent for an ordinary pair -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

/-- Under the geometric centre hypothesis the ambient parameter passes the integral
Kottwitz test. Its inverse defines a unique weight on the full Picard quotient. -/
def OrdinaryCharacterDescentStatement : Prop :=
  Local.GeometricArcCentreStatement.{u,u} →
  ∀ (P : OrdinaryPair.{u,i,y}) (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
    (ξ : fixedDual (torusAction P.F (SeparableClosure P.F) P.J.group)),
    P.IsCompletedParameter e ξ →
    ∀ M N, P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M →
      P.ambient.IsSectionModel (P.section₀ ≫ P.ν) P.generic_transfer N →
      IntegralKottwitzTest N P.J.torus.isTorus ξ ∧
      (let L := CompletedField P.F
       ∀ {ρ : L ≃ₐ[P.F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
           z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre P.s M L ρ hρ)
         [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
         A.HasKottwitzCoordinates P.J.torus.isTorus hM →
           A.TrivialOnModel N ξ ∧ ∃! χ, A.DescendsTo N ξ χ)

end Langlands.Ngo
