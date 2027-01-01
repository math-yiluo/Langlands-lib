import Langlands.Endoscopy.Cover.DifferenceCover
import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.GroupScheme.Rational.LeviSubgroup

/-! # Twisted Levi subgroups and the partition of absolute roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- An inclusion defined over `F` which becomes a Levi factor of a parabolic
upon some field extension. The parabolic need not descend to `F`. -/
structure IsTwistedLevi {F : Type u} [Field F]
    {M G : GroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G) : Prop where
  ambient : IsConnectedReductive G
  levi : IsConnectedReductive M
  closed : IsClosedSubgroup i
  geometric : ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
    let B := GroupScheme.baseChange (algebraBaseMap F E)
    ∃ (P : GroupScheme (Spec (CommRingCat.of E))) (p : P ⟶ B.obj G) (l : B.obj M ⟶ P),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = B.map i

/-- Indices of complementary roots, with the same character coordinates as both
absolute root sets. -/
abbrev leviComplement {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G) (j : S.toGrp ⟶ M) :
    Finset (splitCharacters F K S) :=
  rootFinset K (j ≫ i) \ rootFinset K j

/-- The common maximal torus and the signed decomposition used in §6.1. -/
def LeviRootPartitionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∃ hji : IsMaximalTorus (j ≫ i),
      ∀ hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp,
        rootFinset K j ⊆ rootFinset K (j ≫ i) ∧
        ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
        ∃ e : (↥(rootFinset K j) ⊕ ↥(leviComplement K i j)) ≃ ↥(rootFinset K (j ≫ i)),
          (CoverDatum.ofRoots hi.levi hj hS).IsPartition (CoverDatum.ofRootSet hS hC)
            (CoverDatum.ofRoots hi.ambient hji hS) e

end Langlands.Endoscopy.Cover
