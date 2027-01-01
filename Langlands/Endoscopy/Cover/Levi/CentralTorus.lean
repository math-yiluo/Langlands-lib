import Langlands.AbelianScheme.Isogeny
import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.GroupScheme.Rational.ReductiveRadicalCenterStatement

/-! # The connected central torus of a twisted Levi -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- The largest central torus is the reduced connected centre geometrically, maps by
isogeny to the abelianization and cuts out the Levi by centralization. -/
def LeviCentralTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] (M : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive M →
    (∃ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
      IsLargestCentralSubtorus z) ∧
    ∀ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M),
      IsLargestCentralSubtorus z →
      IsGeometricSolvableRadical z ∧
      (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M),
        IsMaximalTorus j → ∃! t : Z ⟶ S, CommGroupScheme.groupHom t ≫ j = z) ∧
      (∀ (K : Type u) [Field K] [Algebra F K],
        let B := GroupScheme.baseChange (algebraBaseMap F K)
        let C := CommGroupScheme.baseChange (algebraBaseMap F K)
        IsLargestCentralSubtorus (Z := C.obj Z) (B.map z) ∧
        ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M),
          IsMaximalTorus j → IsSplitTorus (C.obj S).toGrp → IsSplitTorus (C.obj Z).toGrp) ∧
      (∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
        IsLeviAbelianization q → IsIsogeny (z ≫ q) ∧
        ∀ (K : Type u) [Field K] [Algebra F K],
          IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z).toGrp →
          let pull := characterLattice.baseChangePullback F K (leviTorusMap z q)
          IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj A).toGrp ∧
            Function.Injective pull ∧ Finite (splitCharacters F K Z ⧸ pull.range)) ∧
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G), IsTwistedLevi i →
        (torusCentralizer (z ≫ i)).IsRepresentedBy i

end Langlands.Endoscopy.Cover
