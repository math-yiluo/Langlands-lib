import Langlands.Ngo.Hitchin.PointIdealCoordinates
import Langlands.Ngo.Hitchin.UnitComponents
import Langlands.Ngo.Hitchin.UnitTorsorsProof
import Langlands.Ngo.Hitchin.GmFrameProof
import Langlands.Ngo.Hitchin.PicardExtension
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Degree for induced units on a smooth integral cover -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [IsAlgClosed k] (Z : Over (Spec (.of k)))
  [IsIntegral Z.left] [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom]

namespace Multidegree

omit [IsAlgClosed k] [IsIntegral Z.left] [IsProper Z.hom] in
private theorem dim_le : topologicalKrullDim Z.left ≤ 1 := by
  exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Z.hom 1

private def generator (i : Z.left ⟶ Z.left) [IsIso i] [IsProper (i ≫ Z.hom)]
    [SmoothOfRelativeDimension 1 (i ≫ Z.hom)] : PointGenerator Z i (dim_le Z) ⊤ := by
  apply chartClass
  simp

omit [IsAlgClosed k] in
private lemma gen (H : AddSubgroup (lineComponents Z))
    (hH : ∀ x : Z.left, ∀ hx : IsClosed {x},
      ∃ h : (Scheme.IdealSheafData.vanishingIdeal (X := Z.left) ⟨{x}, hx⟩).IsInvertible,
        lineClass Z (idealClass h) ∈ H) (x : lineComponents Z) : x ∈ H := by
  obtain ⟨v, rfl⟩ := lineClass_surjective Z x
  exact generated Z.hom (dim_le Z) Set.univ (by simp) (H.comap (lineClass Z))
    (fun x _ hx => hH x hx) v

/-- Pullback along any curve automorphism gives the same degree coordinate. -/
private lemma coordinate (i : Z.left ⟶ Z.left) [IsIso i] [IsProper (i ≫ Z.hom)]
    [SmoothOfRelativeDimension 1 (i ≫ Z.hom)] (x : Z.left) (hx : IsClosed {x}) :
    ∃ h : (Scheme.IdealSheafData.vanishingIdeal (X := Z.left) ⟨{x}, hx⟩).IsInvertible,
      componentDegree Z i (dim_le Z) (lineClass Z (idealClass h)) = -1 := by
  let a := generator Z i
  obtain ⟨h, he⟩ := a.point x (by simp) ((inferInstance : Surjective i).surj x) hx
  exact ⟨h, (congrArg _ he).trans a.degree⟩

private lemma degree_bijective (i : Z.left ⟶ Z.left) [IsIso i] [IsProper (i ≫ Z.hom)]
    [SmoothOfRelativeDimension 1 (i ≫ Z.hom)] :
    Function.Bijective (componentDegree Z i (dim_le Z)) := by
  let a := generator Z i
  let d := componentDegree Z i (dim_le Z)
  let b : ℤ →+ lineComponents Z := {
    toFun := fun n => (-n) • lineClass Z a.val
    map_zero' := by simp
    map_add' := by intro n m; rw [neg_add, add_zsmul] }
  have hd : d (lineClass Z a.val) = -1 := a.degree
  have h : Function.LeftInverse b d := by
    refine gen Z ((b.comp d).eqLocus (AddMonoidHom.id _)) ?_
    intro x hx
    obtain ⟨v, he⟩ := a.point x (by simp) ((inferInstance : Surjective i).surj x) hx
    refine ⟨v, ?_⟩
    rw [he]
    change (-(d (lineClass Z a.val))) • lineClass Z a.val = _
    rw [hd, neg_neg, one_smul]
    rfl
  refine ⟨h.injective, fun n => ⟨b n, ?_⟩⟩
  change d ((-n) • lineClass Z a.val) = n
  rw [map_zsmul d (-n) _, hd]
  simp

/-- Degree identifies line components with the integers for a smooth
proper integral curve over an algebraically closed field. -/
def integralDegree : lineComponents Z ≃+ ℤ := by
  have : IsProper (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  have : SmoothOfRelativeDimension 1 (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  exact AddEquiv.ofBijective _ (degree_bijective Z (𝟙 _))

private theorem integralDegree_apply (M : Langlands.AlgebraicGeometry.Picard.Group Z.left) :
    integralDegree Z (lineClass Z M) = degreeHom Z.hom (dim_le Z) M := by
  have : IsProper (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  change componentDegree Z (𝟙 _) (dim_le Z) (lineClass Z M) = _
  rw [componentDegree_apply, Group.pullback_id, AddMonoidHom.id_apply]
  simp only [Category.id_comp]

theorem integralDegree_classOf (L : LineBundle Z.left) :
    integralDegree Z (lineClass Z L.classOf) = Curve.degree Z L := by
  rw [integralDegree_apply, degreeHom_classOf]

theorem integralDegree_pull (i : Z.left ⟶ Z.left) [IsIso i] (hi : i ≫ Z.hom = Z.hom)
    (M : Langlands.AlgebraicGeometry.Picard.Group Z.left) :
    integralDegree Z (lineClass Z (Group.pullback i M)) = integralDegree Z (lineClass Z M) := by
  have : IsProper (i ≫ Z.hom) := by rw [hi]; infer_instance
  have : SmoothOfRelativeDimension 1 (i ≫ Z.hom) := by rw [hi]; infer_instance
  have : IsProper (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  have : SmoothOfRelativeDimension 1 (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  have he : ∀ t, componentDegree Z i (dim_le Z) t = componentDegree Z (𝟙 _) (dim_le Z) t := by
    refine gen Z ((componentDegree Z i (dim_le Z)).eqLocus (componentDegree Z (𝟙 _) (dim_le Z))) ?_
    intro x hx
    obtain ⟨h, h₁⟩ := coordinate Z i x hx
    obtain ⟨_, h₂⟩ := coordinate Z (𝟙 _) x hx
    exact ⟨h, h₁.trans h₂.symm⟩
  specialize he (lineClass Z M)
  rw [componentDegree_apply] at he
  rw [integralDegree_apply]
  simpa only [hi] using! he

end Multidegree

namespace UnitRestriction

open CategoryTheory.Limits

section Comparison
variable {U V : Scheme.{u}} {f : U ⟶ V} {J K : CommGroupScheme V}
    (E : UnitRestriction f J) (D : UnitRestriction f K)

private lemma units_natural {T T' : Over V} (a : T' ⟶ T) (x : T ⟶ J.X) :
    ((E.points T').trans (D.points T').symm) (a ≫ x) =
      a ≫ ((E.points T).trans (D.points T).symm) x := by
  apply (D.points T').injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, E.natural, D.natural]

/-- Compare two representing groups through their units on every test. -/
def unitsIso : J.toGrp ≅ K.toGrp :=
  isoOfPoints (fun T => (E.points T).trans (D.points T).symm) (E.units_natural D)

theorem unitsIso_points (T : Over V) (g : T ⟶ J.X) :
    D.points T (g ≫ (E.unitsIso D).hom.hom.hom) = E.points T g := by
  unfold unitsIso
  rw [comp_isoOfPoints_hom (G := J.toGrp) (H := K.toGrp) _ (E.units_natural D)]
  exact (D.points T).apply_symm_apply _

variable (i : U ⟶ U) [IsIso i] (hi : i ≫ f = f)

private theorem square (hi : i ≫ f = f) : IsPullback i f f (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨by rw [hi, Category.comp_id]⟩

/-- The endomorphism of restricted units induced by pullback along a deck transformation. -/
def deckMap : J ⟶ J :=
  Additive.ofMul ((baseChangeIdIso J.toGrp).inv ≫
    ((E.baseChange (square i hi)).unitsIso E).hom)

end Comparison

variable {Z} {Y : Over (Spec (.of k))} (p : Z ⟶ Y)
  {J : CommGroupScheme Y.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
  (E : UnitRestriction p.left J)

/-- Degree on components for the group of units of a finite locally free cover
whose source is a smooth proper integral curve. -/
def degree : picardComponents Y J ≃+ ℤ :=
  (E.components p unitTorsorStatement GmFrame.gmFrameEquivalence).trans
    (Multidegree.integralDegree Z)

theorem degree_class (R : FppfTorsor J.toGrp) :
    E.degree p (picardClass Y J R) = Multidegree.integralDegree Z (lineClass Z
      ((unitTorsorStatement p.left J E).some.toClass GmFrame.gmFrameEquivalence R)) := rfl

/-- Pulling back units along a deck transformation acts trivially on components. -/
theorem degree_deckMap (i : Z.left ⟶ Z.left) [IsIso i] (hi : i ≫ p.left = p.left)
    (x : picardComponents Y J) :
    E.degree p (picardComponentsMap Y (E.deckMap i hi) x) = E.degree p x := by
  obtain ⟨R, rfl⟩ := picardClass_surjective Y J x
  let h := square i hi
  let e := (E.baseChange h).unitsIso E
  let a := (Along.id (R.pullback (𝟙 _))).changeGroup (baseChangeIdIso J.toGrp) e
    (CommGroupScheme.groupHom (E.deckMap i hi)) (by
      change _ ≫ 𝟙 _ = ((baseChangeIdIso J.toGrp).inv ≫ e.hom) ≫ e.inv
      simp)
  have hi' : i ≫ Z.hom = Z.hom := by
    rw [← Over.w p, ← Category.assoc, hi]
  let F := (unitTorsorStatement p.left J E).some
  have w := F.toClass_pull F h e ((E.baseChange h).unitsIso_points E)
    GmFrame.gmFrameEquivalence R
  rw [← picardClass_hom Y J R.pullbackId, picardComponentsMap_class Y _ a,
    picardClass_hom Y J R.pullbackId, degree_class, degree_class, w,
    Multidegree.integralDegree_pull Z i hi']

end UnitRestriction

end Langlands.Ngo.Hitchin
