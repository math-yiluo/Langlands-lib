import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionEtale
import Langlands.GroupScheme.AffineWeilSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smoothness of actual affine-chart Weil restrictions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

namespace Langlands.Algebra

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- The finite-type affine Weil algebra of a smooth algebra is smooth. -/
theorem weilRestrictionFiniteType_smooth [Algebra.Smooth B C] :
    Algebra.Smooth A (WeilRestrictionFiniteType A B C) :=
  Algebra.Smooth.of_equiv (WeilRestrictionFiniteType.finitePresentationAlgEquiv A B C).symm

end Langlands.Algebra

namespace Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- The affine Weil restriction of an affine smooth scheme is smooth. -/
instance affineWeilRestriction_smooth (X : Over (Spec (CommRingCat.of B))) [IsAffine X.left]
    [LocallyOfFiniteType X.hom] [Smooth X.hom] :
    Smooth (affineWeilRestriction A B X).hom := by
  have := affineCoordinate_smooth B X
  have := Langlands.Algebra.weilRestrictionFiniteType_smooth A B (AffineCoordinateRing B X)
  change Smooth (Spec.algebraMap A
    (Langlands.Algebra.WeilRestrictionFiniteType A B (AffineCoordinateRing B X)))
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance openOver_smooth (Y : Over (Spec (CommRingCat.of B))) [Smooth Y.hom] (U : Y.left.Opens) :
    Smooth (openOver B Y U).hom :=
  inferInstanceAs (Smooth (U.ι ≫ Y.hom))

/-- The glued affine-chart Weil restriction of a smooth scheme is smooth. -/
instance affineChartWeilRestriction_smooth (Y : Over (Spec (CommRingCat.of B)))
    [LocallyOfFiniteType Y.hom] [Smooth Y.hom] :
    Smooth (affineChartWeilRestriction A B Y).hom := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth)
    (affineChartWeilRestrictionOpenCover A B Y)
  intro U
  change Smooth
    ((affineChartWeilRestrictionι A B Y U).left ≫ (affineChartWeilRestriction A B Y).hom)
  rw [Over.w]
  infer_instance

end Langlands.AlgebraicGeometry.PointTopology
