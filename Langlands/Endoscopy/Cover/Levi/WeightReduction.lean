import Langlands.Endoscopy.Cover.Levi.OrbitReduction
import Langlands.Endoscopy.Cover.Levi.WeightDatum

/-! # Restriction from complementary Weyl orbits to central weights -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- The second signed surjection in Fact 6.1.7, with the fibre identities
both on the abelianization and after pullback to the maximal torus. -/
def LeviWeightReductionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
    IsLargestCentralSubtorus z →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp)
      (t : Z ⟶ S), CommGroupScheme.groupHom t ≫ j = z →
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∀ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let C := CoverDatum.ofRootSet hS hC
    ∀ (D : CoverDatum F K A ↥(leviOrbitSet K i hj))
      (π : AdmissibleSet.Reduction C.toAdmissibleSet D.toAdmissibleSet),
    IsLeviOrbitReduction i hj q C D π →
    ∀ E : CoverDatum F K A ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z q E →
    ∃ r : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet,
      (∀ α, (r (π α)).val = characterLattice.baseChangePullback F K t α.val) ∧
      D.IsReduction E (𝟙 A) r ∧ C.IsReduction E (leviTorusMap j q) (r.comp π)

end Langlands.Endoscopy.Cover
