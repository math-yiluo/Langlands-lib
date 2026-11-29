import Langlands.GroupScheme.Torus.GaloisNormRational
import Langlands.GroupScheme.AffineWeilUnit

/-! # The Galois norm after the scalar-extension unit -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

section BaseChange

variable (C D A : Type u) [CommRing C] [CommRing D] [CommRing A]
  [Algebra C D] [Algebra C A] [Algebra D A] [IsScalarTower C D A]
  (G : GroupScheme (Spec (CommRingCat.of C)))

/-- The two pullback comparisons of affine points are inverse to each other. -/
theorem affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv
    (p : G.affinePoints (CommAlgCat.of C A)) :
    Lie.affineBaseChangeEquiv C D G A (affinePointsBaseChangeMulEquiv C D A G p) = p := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left]
  have h := affinePointsBaseChangeMulEquiv_symm_left C D A G
    (affinePointsBaseChangeMulEquiv C D A G p)
  rw [MulEquiv.symm_apply_apply] at h
  exact h.symm

end BaseChange

namespace GaloisNorm

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]
  (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]
  [LocallyOfFiniteType T.X.hom]

private theorem unitNorm_moduleProjective : Module.Projective k L :=
  Module.Projective.of_free

attribute [local instance] unitNorm_moduleProjective

/-- The algebraic norm after the scalar-extension unit is the `[L : k]`-th power on every
affine test algebra. -/
theorem unit_norm_affinePoints (A : Type u) [CommRing A] [Algebra k A]
    (p : affinePoints T.toGrp (CommAlgCat.of k A)) :
    p ≫ (AffineWeil.unit k L T.toGrp ≫ norm k L T).hom.hom = p ^ Module.finrank k L := by
  rw [Grp.comp_hom_hom, ← Category.assoc]
  rw [norm_affinePoints]
  have hu := AffineWeil.unit_affinePoints k L T.toGrp (CommAlgCat.of k A) p
  rw [affinePointsTarget_apply] at hu
  change TensorGaloisPoint.norm k L A T
      (Lie.affineBaseChangeEquiv k L T.toGrp (L ⊗[k] A)
        (AffineWeil.pointsEquiv k L (AffineWeil.unitBaseChange k L T.toGrp) A
          (p ≫ (AffineWeil.unit k L T.toGrp).hom.hom))) = _
  rw [hu]
  change TensorGaloisPoint.norm k L A T
      (Lie.affineBaseChangeEquiv k L T.toGrp (L ⊗[k] A)
        (affinePointsBaseChangeMulEquiv k L (L ⊗[k] A) T.toGrp
          (TensorGaloisPoint.extend k L A T.toGrp p))) = _
  rw [affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv,
    TensorGaloisPoint.norm_extend]

/-- On rational points, the algebraic norm after the scalar-extension unit is the
`[L : k]`-th power. -/
theorem unit_norm_rationalPoints (y : rationalPoints T.toGrp) :
    rationalPoints.map (AffineWeil.unit k L T.toGrp ≫ norm k L T) y =
      y ^ Module.finrank k L := by
  apply (GaloisPointComparison.rationalCoeffEquiv k T.toGrp).injective
  rw [GaloisPointComparison.rationalCoeffEquiv_map, affinePointsTarget_apply,
    unit_norm_affinePoints, map_pow]

end GaloisNorm

end Langlands.GroupScheme
