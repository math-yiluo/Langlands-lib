import Langlands.Endoscopy.MW.LeviMatch

/-! # Rational normalizers on the elliptic locus of a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor LeviNorm

/-- The split-torus condition used for a strongly regular elliptic point.
Every split subtorus of the stabilizer in the Levi is central in the Levi. -/
def LeviSpace.CentralSplitStabilizer {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G} (L : LeviSpace α)
    (m : rationalPoints L.M) : Prop :=
  ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (f : S.toGrp ⟶ L.M),
    IsSplitSubtorus f → f ≫ (adjointAt L.origin.actM m).hom = f → IsCentral f

/-- On the ambient strongly regular locus, the split-torus condition forces
any rational conjugator back into the Levi space to normalize that space.
In particular a fixed endoscopic Levi point can be matched using this normalizer. -/
def LeviNormalizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G}, FiniteGeometricOuterOrder α → ∀ (L : LeviSpace α) (m : rationalPoints L.M),
    letI := L.reductive.isAffineHom
    letI := L.levi.isConnectedReductive.isAffineHom
    let j := L.normInclusion
    StronglyRegular α (j.rational m) → L.CentralSplitStabilizer m →
      (∀ (g : rationalPoints G) (p : rationalPoints L.M),
        (rationalTwist α).conj g (j.rational m) = j.rational p → L.Transports L g) ∧
      ∀ {H J : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] {θ : H ≅ H} {φ : J ≅ J}
        (R : Inclusion θ φ) (n : NormChart (geometricTwist L.origin.actM) (geometricTwist φ))
        (N : NormChart (geometricTwist α) (geometricTwist θ)),
        n.WeylCompatibility → N.WeylCompatibility → Aligned j R n N → Descends n →
        ∀ δ : rationalPoints J, TwistedSemisimple φ δ →
          (D N (R.rational δ) (j.rational m) ↔
            ∃ (g : rationalPoints G) (p : rationalPoints L.M), L.Transports L g ∧
              (rationalTwist α).conj g (j.rational m) = j.rational p ∧ D n δ p)

end Langlands.Endoscopy.MW
