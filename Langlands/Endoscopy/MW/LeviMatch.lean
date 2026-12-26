import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.MW.LeviCentralizer

/-! Matching at a fixed rational endoscopic Levi point. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor LeviNorm

/-- For a semisimple endoscopic Levi point, its ambient matches are exactly
those strongly regular ambient points that are rationally conjugate to its
Levi matches. The endoscopic point is kept fixed. -/
def LeviMatchStatement : Prop :=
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
      ∀ δ : rationalPoints J, TwistedSemisimple φ δ → ∀ q : rationalPoints G,
        D N (R.rational δ) q ↔ StronglyRegular α q ∧
          ∃ (g : rationalPoints G) (m : rationalPoints L.M),
            (rationalTwist α).conj g q = L.normInclusion.rational m ∧ D n δ m

end Langlands.Endoscopy.MW
