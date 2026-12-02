import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Evaluation on points of a Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

/-- Evaluating the scalar extension of an affine point agrees with the tensor-valued
description of Weil restriction, followed by scalar multiplication. -/
theorem weilEvaluation_affinePointMap (R : CommAlgCat.{u} (CommRingCat.of l))
    (C : Type u) [CommRing C] [Algebra k C] (a : C →ₐ[k] R)
    (x : (weilRestriction k l G).affinePoints (CommAlgCat.of (CommRingCat.of k) C)) :
    affinePointsBaseChangeMulEquiv k l R (weilRestriction k l G)
        ((weilRestriction k l G).affinePointMap (CommAlgCat.ofHom a) x) ≫
        (weilEvaluation k l G).hom.hom =
      G.affinePointMap
        (CommAlgCat.ofHom ((AlgHom.liftEquiv k l C R) a))
        (AffineWeil.pointsEquiv k l G C x) := by
  have h : CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := l) l a) ≫
      AffineWeil.evaluationCoefficientMap k l R =
        CommAlgCat.ofHom ((AlgHom.liftEquiv k l C R) a) := by
    apply CommAlgCat.hom_ext
    ext c
    change (AffineWeil.evaluationCoefficientMap k l R).hom (1 ⊗ₜ[k] a c) =
      ((AlgHom.liftEquiv k l C R) a) (1 ⊗ₜ[k] c)
    simp [AffineWeil.evaluationCoefficientMap, Algebra.smul_def]
  rw [AffineWeil.evaluation_affinePoints]
  change G.affinePointMap (AffineWeil.evaluationCoefficientMap k l R)
    (AffineWeil.pointsEquiv k l G R ((affinePointsBaseChangeMulEquiv k l R
      (weilRestriction k l G)).symm (affinePointsBaseChangeMulEquiv k l R
        (weilRestriction k l G) ((weilRestriction k l G).affinePointMap
          (CommAlgCat.ofHom a) x)))) = _
  rw [MulEquiv.symm_apply_apply, AffineWeil.pointsEquiv_naturality, ← MonoidHom.comp_apply,
    ← GroupScheme.affinePointMap_comp, h]
  rfl

/-- `weilEvaluation_affinePointMap` for a coefficient ring carrying its own compatible
`k`- and `l`-algebra structures. -/
theorem weilEvaluation_affinePointMap_of_tower (A : Type u) [CommRing A] [Algebra l A]
    [instA : Algebra k A] [IsScalarTower k l A]
    (C : Type u) [CommRing C] [Algebra k C] (a : C →ₐ[k] A)
    (x : (weilRestriction k l G).affinePoints (CommAlgCat.of (CommRingCat.of k) C)) :
    affinePointsBaseChangeMulEquiv k l A (weilRestriction k l G)
        ((weilRestriction k l G).affinePointMap (CommAlgCat.ofHom a) x) ≫
        (weilEvaluation k l G).hom.hom =
      G.affinePointMap
        (CommAlgCat.ofHom ((AlgHom.liftEquiv k l C A) a))
        (AffineWeil.pointsEquiv k l G C x) := by
  have h : instA = Algebra.compHom A (algebraMap k l) :=
    Algebra.algebra_ext _ _ fun c => by
      rw [IsScalarTower.algebraMap_apply k l A]
      rfl
  subst h
  exact weilEvaluation_affinePointMap k l G (CommAlgCat.of (CommRingCat.of l) A) C a x

private theorem weilEvaluation_affineBasePoint (R : CommAlgCat.{u} (CommRingCat.of l))
    (x : (weilRestriction k l G).affinePoints (CommAlgCat.of (CommRingCat.of k) k)) :
    affinePointsBaseChangeMulEquiv k l R (weilRestriction k l G)
        ((weilRestriction k l G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k R)) x) ≫
        (weilEvaluation k l G).hom.hom =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId l R))
        (AffineWeil.basePointsEquiv k l G x) := by
  have h : (AlgHom.liftEquiv k l k R) (Algebra.ofId k R) =
      (Algebra.ofId l R).comp (Algebra.TensorProduct.rid k l l).toAlgHom := by
    ext
  rw [weilEvaluation_affinePointMap, h]
  change G.affinePointMap
    (CommAlgCat.ofHom (Algebra.TensorProduct.rid k l l).toAlgHom ≫
      CommAlgCat.ofHom (Algebra.ofId l R)) (AffineWeil.pointsEquiv k l G k x) = _
  rw [GroupScheme.affinePointMap_comp]
  rfl

/-- Extending a rational point to `l` and evaluating it gives the canonical
identification `R_{l/k}(G)(k) ≃ G(l)`. -/
theorem weilEvaluation_rationalExtend (x : rationalPoints (weilRestriction k l G)) :
    rationalPoints.map (weilEvaluation k l G)
        (rationalExtend k l (weilRestriction k l G) x) =
      weilRationalPointsEquiv k l G x := by
  let H := weilRestriction k l G
  let xₗ := rationalExtend k l H x
  let R := CommAlgCat.of (CommRingCat.of l) l
  have h₁ : rationalCoeffEquiv l (baseChanged k l H) xₗ =
      affinePointsBaseChangeMulEquiv k l R H
        (H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k R)) (rationalCoeffEquiv k H x)) := by
    apply (affinePointsBaseChangeMulEquiv k l R H).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    rw [affinePointsBaseChangeMulEquiv_symm_left, rationalCoeffEquiv_left,
      rationalExtend_fst]
    change baseMap k l ≫ x.left =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ (rationalCoeffEquiv k H x).left
    rw [rationalCoeffEquiv_left]
  apply (rationalCoeffEquiv l G).injective
  rw [rationalCoeffEquiv_map]
  change (rationalCoeffEquiv l (baseChanged k l H) xₗ) ≫ (weilEvaluation k l G).hom.hom =
    AffineWeil.basePointsEquiv k l G (rationalCoeffEquiv k H x)
  rw [h₁]
  exact (weilEvaluation_affineBasePoint k l G R (rationalCoeffEquiv k H x)).trans (by
    change G.affinePointMap (𝟙 _) _ = _
    rw [GroupScheme.affinePointMap_id]
    rfl)

variable {k l G}

/-- Evaluation commutes with the inner automorphism defined by a ground-field point. -/
theorem weilEvaluation_innerIso (x : rationalPoints (weilRestriction k l G)) :
    (GroupScheme.baseChange (baseMap k l)).map
        ((weilRestriction k l G).innerIso x).hom ≫ weilEvaluation k l G =
      weilEvaluation k l G ≫ (G.innerIso (weilRationalPointsEquiv k l G x)).hom := by
  rw [baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint,
    innerIso_hom_comp, ← rationalPoints.map_apply, weilEvaluation_rationalExtend]

end Langlands.Geometry.Building
