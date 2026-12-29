import Langlands.Ngo.OrdinaryCharacterDescent

/-! # Ordinary comparison by one full weighted count -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open scoped CategoryTheory.MonObj ValuativeRel

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

/-- At a common geometric Frobenius the inverse parameter determines a unique
ambient weight. Compare the two full counts using any common open subgroup
of the neutral integral point groups in the matching torus. -/
def OrdinaryWeightedCountStatement : Prop :=
  Local.GeometricArcCentreStatement.{u,u} →
  ∀ P : OrdinaryPair.{u,i,y},
    Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
    ∃ ξ, (∀ (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F) ψ, P.IsCompletedParameter e ψ ↔ ψ = ξ) ∧
    ∃ Fr : Gal(SeparableClosure P.F/P.F),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] ∧
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    ∃ (M M' : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp)
      (N N' : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp),
    P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M ∧
    P.ambient.IsSectionModel (P.section₀ ≫ P.ν) P.generic_transfer M' ∧
    P.endoscopic.IsNeutralModel P.section₀ P.generic N ∧
    P.endoscopic.IsSectionModel P.section₀ P.generic N' ∧
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      (∃ (hM : M.IsSmooth) (_hc : GeometricallyConnected M.group.X.hom),
        A.HasKottwitzCoordinates P.J.torus.isTorus hM) ∧
    ∃ (U : A.FullFibre M') (V : B.FullFibre N'),
      0 < U.stable.re ∧ 0 < V.stable.re ∧
      IntegralKottwitzTest M' P.J.torus.isTorus ξ ∧ A.TrivialOnModel M' ξ ∧
      ∃ χ, A.DescendsTo M' ξ χ ∧ (∀ ψ, A.DescendsTo M' ξ ψ → ψ = χ) ∧
      ∃ i : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K i.hom ∧
      letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
      let S := M.integralPoints
      let T := N.integralPoints.comap (rationalPoints.map i.hom)
      IsOpen (↑(S ⊓ T) : Set (rationalPoints P.J.group.toGrp)) ∧
      ∀ Z : Subgroup (rationalPoints P.J.group.toGrp),
        IsOpen (↑Z : Set (rationalPoints P.J.group.toGrp)) → Z ≤ S → Z ≤ T →
        0 < Z.relIndex S ∧ 0 < Z.relIndex T ∧
        (P.Comparison ↔ (Z.relIndex T : ℂ) * U.weighted χ =
          (Nat.card P.k : ℂ) ^ P.exponent * ((Z.relIndex S : ℂ) * V.stable))

end Langlands.Ngo
