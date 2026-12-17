import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.PicardFamilyComponents
import Langlands.GroupScheme.RelativeIdentityComponent

/-!
# Neutral comparison over the generically regular base

Specialize the neutral inclusion to the curves occurring in Ngô §6.1.
The regular locus of each curve supplies the connected fibres needed
for the geometric finiteness comparison of Lemma 4.10.2.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

/-- For a family of generically regular parameters, both centralizers are
affine on the geometric test curves. Their Picard component groups are
finite simultaneously. Both groups at any regular mark have geometrically
connected fibres. -/
def RegularNeutralComparisonStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]
    (A : Over B) (C : Over X.left) (rs : C.left.Opens) (a : Parameter X C A)
    (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]
    [GeometricallyConnected (J.X.hom ∣_ rs)] (i : J' ⟶ J),
    IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    genericallyRegular X rs a = ⊤ →
      Smooth J'.X.hom ∧
      GeometricCentralizersAffine X J a ∧ GeometricCentralizersAffine X J' a ∧
      (∀ (L : Type u) [Field L] [IsAlgClosed L] (s : Spec (CommRingCat.of L) ⟶ A.left),
        Anisotropic (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) ↔
          Finite (componentsAt X J' a s)) ∧
      ∀ x : A ⟶ X, regularAt X rs a x = ⊤ →
        GeometricallyConnected (markedGroup X J a x).X.hom ∧
        GeometricallyConnected (markedGroup X J' a x).X.hom

end Langlands.Ngo.Hitchin
