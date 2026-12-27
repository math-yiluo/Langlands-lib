import Langlands.Ngo.KottwitzCosetMass

/-! # The ordinary comparison with normalized coordinates on a given pair of fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

/-- With geometric Frobenius and a single completed parameter, choose Kottwitz
coordinates on the ambient fibre. For every matching pair of Haar measures,
compare the two counts with the integral subgroup volumes left explicit. -/
def OrdinaryKottwitzStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y}) (Fr : Gal(SeparableClosure P.F/P.F)),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] →
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∀ {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)}
      {M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp} {N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp}
      [GeometricallyConnected M.group.X.hom] [GeometricallyConnected N.group.X.hom]
      (hM : M.IsSmooth), N.IsSmooth →
    ∀ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ)
      (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
    ∃ C, (A.withCoordinates C).HasKottwitzCoordinates P.J.torus.isTorus hM ∧
      ∀ (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ξ,
      (∀ ψ, P.IsCompletedParameter e ψ ↔ ψ = ξ) →
      letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
      letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
      letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
      letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
      ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
      P.Matching dt du →
      let v := (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ)
      let w := (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ)
      v ≠ 0 ∧ w ≠ 0 ∧
        (P.Comparison ↔ w * (A.withCoordinates C).weighted h ξ =
          (Nat.card P.k : ℂ) ^ P.exponent * (v * stableCard g))

end Langlands.Ngo
