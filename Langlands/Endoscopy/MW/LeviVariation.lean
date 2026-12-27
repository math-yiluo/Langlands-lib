import Langlands.Endoscopy.MW.LeviMatch
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.EndomorphismFixedSubgroup

/-! # Full stabilizers along a central cocharacter of a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

/-- A defining cocharacter in the fixed split center works simultaneously for
all Levi points. The finite exceptional set may depend on the point. -/
def LeviVariationStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G}, FiniteGeometricOuterOrder α → ∀ (L : LeviSpace α) (C : L.Center),
    let j := L.normInclusion
    let β := L.origin.actM
    let bar := baseChangeBasePoint (toAlgebraicClosure F)
    ∃ ν : cocharacterLattice C.torus,
      let ψ := CommGroupScheme.groupHom ν ≫ C.i
      (Dynamic.parabolic (ψ ≫ L.m)).IsRepresentedBy L.i ∧
      Dynamic.centralizer (ψ ≫ L.m) = SubgroupFunctor.range L.m ∧
      ∀ m : rationalPoints L.M, ∀ᶠ t in cofinite,
        let q := j.rational (rationalPoints.map ψ t * m)
        endomorphismFixedSubgroup (adjointAt α q).hom =
          (endomorphismFixedSubgroup (adjointAt β m).hom).map L.m ∧
        (rationalTwist (geometricTwist α)).centralizer (bar G q) =
          ((rationalTwist (geometricTwist β)).centralizer (bar L.M m)).map j.linear

end Langlands.Endoscopy.MW
