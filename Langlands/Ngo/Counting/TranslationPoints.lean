import Langlands.Ngo.Counting.CompactTranslation

/-! # Twisted geometric points as fixed points on the base change -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.TranslationModel

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

variable (k : Type u) [Field k] (X : Over (Spec (.of k)))

private def basePointEquiv : RingPoint k X (AlgebraicClosure k) ≃
    RationalPoint ((geometricBaseChange k (AlgebraicClosure k)).obj X) where
  toFun x := geometricBaseChangePoint x.left (Over.w x)
  invFun y := Over.homMk (y.left ≫ geometricBaseChangeProj X) (rationalPoint_left_comp_proj_comp y)
  left_inv x := RingPoint.ext k (geometricBaseChangePoint_left_comp_proj x.left (Over.w x))
  right_inv y := geometricBaseChangePoint_left_comp_proj_eq y

@[reassoc]
private lemma basePoint_proj (x : RingPoint k X (AlgebraicClosure k)) :
    (basePointEquiv k X x).left ≫ geometricBaseChangeProj X = x.left :=
  geometricBaseChangePoint_left_comp_proj x.left (Over.w x)

private lemma basePoint_translate (G : CommGroupScheme (Spec (.of k)))
    (a : SchemeAction G.toGrp X) (p : geometricPoints k G)
    (x : RingPoint k X (AlgebraicClosure k)) :
    basePointEquiv k X x ≫ (geometricTranslation k G a p).hom =
      basePointEquiv k X (a.act p x) := by
  let f := specAlgebraicClosure k
  let T := point (AlgebraicClosure k)
  have h (y : RingPoint k X (AlgebraicClosure k)) :
      ((Over.mapPullbackAdj f).homEquiv T X).symm (basePointEquiv k X y) =
        SchemeAction.parameter f T ≫ y := by
    apply Over.OverMorphism.ext
    exact (basePoint_proj k X y).trans (Category.id_comp y.left).symm
  change basePointEquiv k X x ≫ a.relativeTranslation f p = _
  apply ((Over.mapPullbackAdj f).homEquiv T X).symm.injective
  erw [a.relativeTranslation_apply f p, h, h, a.naturality]

variable [Finite k]

private lemma basePoint_frobenius (x y : RingPoint k X (AlgebraicClosure k)) :
    basePointEquiv k X y ≫ baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X) =
      basePointEquiv k X x ↔ y = pointFrobenius k X x := by
  have hF : y.left ≫ (frobeniusIterate (overFrobenius X) 1).left =
      Spec.map (powCardPowRingHom k (AlgebraicClosure k) 1) ≫ y.left :=
    isFrobenius_frobeniusIterate_overFrobenius_left X 1 y.left _ (powCardPowRingHom_apply 1)
  have hσ : (geometricFrobeniusField k).inv =
      Spec.map (powCardPowRingHom k (AlgebraicClosure k) 1) := by
    simpa only [Nat.zero_add, Iso.pow_one] using (geometricFrobeniusField_pow_inv (k := k) 0)
  have h : basePointEquiv k X y ≫ baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X) =
      basePointEquiv k X x ↔ y.left ≫ (frobeniusIterate (overFrobenius X) 1).left = x.left := by
    constructor
    · intro he
      have h' := congrArg (fun z ↦ z.left ≫ geometricBaseChangeProj X) he
      simpa [basePoint_proj, basePoint_proj_assoc, modelFrobenius_left_comp_proj] using! h'
    · intro he
      refine rationalPoint_ext ?_
      simpa [basePoint_proj, basePoint_proj_assoc, modelFrobenius_left_comp_proj] using! he
  erw [h, hF, ← hσ, Iso.inv_comp_eq]
  constructor
  · intro he
    exact RingPoint.ext k he
  · intro he
    exact congrArg (fun z : RingPoint k X (AlgebraicClosure k) ↦ z.left) he

/-- The fixed point equation for inverse translation followed by the model
Frobenius is the twist equation with geometric Frobenius on points. -/
def twistEquiv (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    (X : Over (Spec (.of k))) (a : SchemeAction G.toGrp X) (p : geometricPoints k G) :
    letI := geometricAction k G a
    FixedTwist p (pointFrobenius k X) ≃
      {x : RationalPoint ((geometricBaseChange k (AlgebraicClosure k)).obj X) //
        x ≫ ((geometricTranslation k G a p⁻¹).hom ≫
          baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X)) = x} := by
  refine Equiv.subtypeEquiv (basePointEquiv k X) ?_
  intro x
  rw [← Category.assoc, basePoint_translate k X G a p⁻¹ x]
  let := geometricAction k G a
  refine Iff.trans ?_ (basePoint_frobenius k X x (p⁻¹ • x)).symm
  exact eq_comm.trans inv_smul_eq_iff.symm

end Langlands.Ngo.Counting.TranslationModel
