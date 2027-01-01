import Langlands.Endoscopy.Cover.Levi.WeightFibres
import Langlands.GroupScheme.Lie.StableSubspaceDeterminant

/-! # The determinant character of a central weight space -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- The action and sign on the weight indices are the usual ones. Pullback
of a label to the centre multiplies the weight by its Lie multiplicity. -/
def IsLeviWeightDatum {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {Z A : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : M ⟶ G) (z : Z.toGrp ⟶ M) (q : M ⟶ A.toGrp)
    (D : CoverDatum F K A ↥(rootFinset K (z ≫ i))) : Prop :=
  (∀ σ β, (D.act σ β).val = characterLattice.galoisRepresentation F K Z σ β.val) ∧
  (∀ β, (D.neg β).val = -β.val) ∧
  ∀ β, characterLattice.baseChangePullback F K (leviTorusMap z q) (D.label β) =
    leviWeightMultiplicity K (z ≫ i) β.val • β.val

/-- The multiple of a nonzero central weight in the character lattice of
the abelianization and its determinant interpretation in Lemma 6.1.6. -/
def LeviWeightDatumStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
    IsLargestCentralSubtorus z →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z).toGrp →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q →
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    let C := CommGroupScheme.baseChange (algebraBaseMap F K)
    letI := hi.ambient.isAffineHom
    letI := (hi.ambient.baseChange_fieldPoint (algebraBaseMap F K)).isAffineHom
    letI := (hi.ambient.baseChange_fieldPoint (algebraBaseMap F K)).smooth
    letI := (hi.levi.baseChange_fieldPoint (algebraBaseMap F K)).isAffineHom
    letI : IsAffine (B.obj M).X.left := isAffine_of_isAffineHom (B.obj M).X.hom
    ∃ D : CoverDatum F K A ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z q D ∧
      ∀ β, ∃ h : Lie.IsAdjointStable (B.obj G) (leviWeightSpace K (z ≫ i) β.val) (B.map i),
        Lie.stableDeterminantCharacter h = characterRestrict (B.map q)
          ((rationalCharacters.equivCharacterLattice (C.obj A)).symm (D.label β))

end Langlands.Endoscopy.Cover
