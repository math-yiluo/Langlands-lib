import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.LeviRationalClasses
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits
import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Rational Lie classes and stabilizers under a Levi inclusion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open RationalLie GeometricLie StableOrbit
open scoped _root_.CategoryTheory.MonObj

/-- The inclusion of a Levi preserves the full stabilizer and gives
a bijection on rational classes for an ambient regular semisimple vector. -/
def LeviLieClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom R.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType R.X.hom],
    IsConnectedReductive G →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ G), IsSplitSubtorus a →
    ∀ i : R ⟶ G, (torusCentralizer a).IsRepresentedBy i →
    ∀ x : Space R,
    let Y := Lie.targetMapLinear i F x
    let r := rationalPoints.map i
    let T := stabilizer (rationalPoints G) Y
    (∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
        IsMaximalTorus j ∧ (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j) →
    T ≤ r.range ∧ T.comap r = stabilizer (rationalPoints R) x ∧
      (∃ χ, Dynamic.centralizer χ = torusCentralizer a ∧
        isotropy (Points K G) (extend K G Y) ≤ leviPoints K χ ∧
        Function.Bijective (leviClassMap K χ (extend K G Y))) ∧
      ∀ (I : Type) (X : I → Space R),
        LieOrbitRepresentatives (rationalPoints R) {z | LieConjugateOver K x z} X →
        LieOrbitRepresentatives (rationalPoints G) {z | LieConjugateOver K Y z}
          (fun l => Lie.targetMapLinear i F (X l))

end Langlands.Endoscopy.Weighted
