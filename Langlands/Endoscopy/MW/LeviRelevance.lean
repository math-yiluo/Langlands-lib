import Langlands.Endoscopy.MW.LeviNorm

/-! # Relevance of an ambient norm chart from a Levi chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor LeviNorm

/-- Relevance is nonemptiness of the rational strongly regular correspondence. -/
def LeviNorm.Relevant {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart (geometricTwist α) (geometricTwist θ)) : Prop :=
  ∃ δ p, D N δ p

/-- One central direction suffices to move every strongly regular Levi pair
into the common strongly regular locus, with point-dependent exceptions. -/
def LeviRelevanceStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J},
    FiniteGeometricOuterOrder α → ∀ (L : LeviSpace α) (R : Inclusion θ φ),
    letI := L.reductive.isAffineHom
    letI := L.levi.isConnectedReductive.isAffineHom
    ∀ (n : NormChart (geometricTwist L.origin.actM) (geometricTwist φ))
      (N : NormChart (geometricTwist α) (geometricTwist θ)),
      n.WeylCompatibility → N.WeylCompatibility → Aligned L.normInclusion R n N → Descends n →
      (Relevant n → Relevant N) ∧
      ∀ C : L.Center, ∃ ν : cocharacterLattice C.torus,
        let ψ := CommGroupScheme.groupHom ν ≫ C.i
        ∀ δ m, D n δ m → ∀ᶠ t in cofinite,
          let p := rationalPoints.map ψ t * m
          ∃ z : rationalPoints J,
            baseChangeBasePoint (toAlgebraicClosure F) J z ∈
              Subgroup.center (rationalPoints (geometricGroup J)) ∧
            D n (z * δ) p ∧ D N (R.rational (z * δ)) (L.normInclusion.rational p)

end Langlands.Endoscopy.MW
