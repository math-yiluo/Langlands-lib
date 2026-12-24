import Langlands.Ngo.OrdinaryKostant

/-! # Ordinary Lie comparison by finite indices and counts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

/-- Compare the two counts with the relative indices of integral points inside
one rational torus. The common open subgroup is their intersection. -/
def OrdinaryMassCriterionStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    ∃ i : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K i.hom ∧
    ∃ Fr : Gal(SeparableClosure P.F/P.F),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] ∧
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    ∀ (M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
      [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F M.group).X.left]
      [Smooth N.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F N.group).X.left],
    IntegralConjugation P.s M L → IntegralConjugation P.t N L →
    let U := M.integralPoints
    let V := N.integralPoints.comap (rationalPoints.map i.hom)
    0 < U.relIndex V ∧ 0 < V.relIndex U ∧
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
      ∀ [Finite (Skeleton A.twists)] [Finite (Skeleton B.twists)],
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        0 < (stableCard h).re ∧ 0 < (stableCard g).re ∧
        ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F,
        (P.Comparison ↔ ∀ ξ, P.IsCompletedParameter e ξ →
          (U.relIndex V : ℂ) * A.weighted h ξ =
            (Nat.card P.k : ℂ) ^ P.exponent * ((V.relIndex U : ℂ) * stableCard g))

end Langlands.Ngo
