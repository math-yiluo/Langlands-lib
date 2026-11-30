import Langlands.AlgebraicGeometry.Picard.MumfordMapPicardClass

/-! # Point classes of Mumford maps restricted to antidiagonal sections -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.AbelianScheme.MumfordPicardClass

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AbelianScheme.Rosati

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (P : Prerequisites.{u}) {S : Scheme.{u}}

/-- Postcomposition with the dual of a homomorphism `f : A ⟶ B` pulls the class back along
`T ×_S A → T ×_S B`, `(t, a) ↦ (t, f a)`. -/
lemma pointClass_dualSchemeMap_hom {A B : AbelianScheme S} (f : A ⟶ B) (WA : DualData A)
    (WB : DualData B) {T : Over S} (p : T ⟶ dualScheme B WB.hasDual) :
    pointClass P A WA (p ≫ dualSchemeMap homPicardZeroPullback f WA.hasDual WB.hasDual) =
      Langlands.AlgebraicGeometry.Picard.Group.pullback ((homFamilySpaceMap f).app T)
        (pointClass P B WB p) := by
  unfold pointClass
  rw [dualPointClass_dualSchemeMap]
  obtain ⟨x, hx⟩ := dualPointClass P.stability B WB.hasDual p
  induction x using Quotient.inductionOn with
  | h L =>
    change ((RigidifiedLineBundle.forget _).obj ((homFamilyPullback f T).obj L)).classOf =
      Langlands.AlgebraicGeometry.Picard.Group.pullback _
        ((RigidifiedLineBundle.forget _).obj L).classOf
    rw [Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf]
    exact (LineBundle.classOf_eq_iff_iso _ _).2
      ⟨(RigidifiedLineBundle.pullbackForgetIso _ _ _).app L⟩

variable {A : AbelianScheme S} (W : DualData A)

/-- Every point class is trivial along the unit section `t ↦ (t, e)` of `T ×_S A → T`: the
classified families are rigidified there. -/
lemma pointClass_relativeSection {T : Over S} (p : T ⟶ dualScheme A W.hasDual) :
    Langlands.AlgebraicGeometry.Picard.Group.pullback
        ((relativeSection A.X.hom (unitSection A) (unitSection_comp A)).app T)
        (pointClass P A W p) = 0 := by
  unfold pointClass
  obtain ⟨x, hx⟩ := dualPointClass P.stability A W.hasDual p
  induction x using Quotient.inductionOn with
  | h L =>
    change Langlands.AlgebraicGeometry.Picard.Group.pullback _
      ((RigidifiedLineBundle.forget _).obj L).classOf = 0
    rw [Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf,
      ← LineBundle.classOf_trivial]
    exact (LineBundle.classOf_eq_iff _ _).2 ⟨L.obj.rigidification.symm⟩

variable (A) in
/-- The section `t ↦ (t, -x t)` of `T ×_S A → T` attached to a point `x : T ⟶ A`. -/
def negSection {T : Over S} (x : T ⟶ A.X) : T.left ⟶ (relativeSpace A.X.hom).obj T :=
  pullback.lift (𝟙 T.left) (x⁻¹).left (by rw [Over.w, Category.id_comp])

@[reassoc (attr := simp)]
lemma negSection_fst {T : Over S} (x : T ⟶ A.X) :
    negSection A x ≫ pullback.fst T.hom A.X.hom = 𝟙 T.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma negSection_snd {T : Over S} (x : T ⟶ A.X) :
    negSection A x ≫ pullback.snd T.hom A.X.hom = (x⁻¹).left :=
  pullback.lift_snd _ _ _

/-- The map induced by a homomorphism carries the section of `x` to the section of the
image point. -/
lemma negSection_homFamilySpaceMap {B : AbelianScheme S} (f : A ⟶ B) {T : Over S}
    (x : T ⟶ A.X) :
    negSection A x ≫ (homFamilySpaceMap f).app T =
      negSection B (x ≫ (groupHom f).hom.hom) := by
  apply pullback.hom_ext
  · simp [homFamilySpaceMap, negSection]
  · simp only [homFamilySpaceMap, negSection, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [← GrpObj.inv_comp]
    rfl

/-- The section of the unit point is the unit section. -/
lemma negSection_one {T : Over S} :
    negSection A (1 : T ⟶ A.X) =
      (relativeSection A.X.hom (unitSection A) (unitSection_comp A)).app T := by
  apply pullback.hom_ext
  · simp [negSection, relativeSection]
  · simp only [negSection, relativeSection, pullback.lift_snd, inv_one]
    rfl

/-- The point `t ↦ (x t, -x t)` of the self-product, written through `negSection`. -/
lemma negSection_pointMap_addition {T : Over S} (x : T ⟶ A.X) :
    negSection A x ≫ (relativeSpace A.X.hom).map x ≫ mumfordAddition A =
      T.hom ≫ unitSection A := by
  let φ : T ⟶ mumfordProduct A := Over.homMk (negSection A x ≫ (relativeSpace A.X.hom).map x)
    (by
      change (negSection A x ≫ (relativeSpace A.X.hom).map x) ≫
        pullback.fst A.X.hom A.X.hom ≫ A.X.hom = _
      simp [relativeSpace, Over.pullback, negSection])
  have h₁ : φ ≫ mumfordFirst A = x := by
    apply Over.OverMorphism.ext
    simp [φ, mumfordFirst, relativeSpace, Over.pullback, negSection]
  have h₂ : φ ≫ mumfordSecond A = x⁻¹ := by
    apply Over.OverMorphism.ext
    simp [φ, mumfordSecond, relativeSpace, Over.pullback, negSection]
  have key : φ ≫ (mumfordFirst A * mumfordSecond A) =
      Over.mkIdTerminal.from T ≫ (1 : Over.mk (𝟙 S) ⟶ A.X) := by
    rw [MonObj.comp_mul, h₁, h₂, mul_inv_cancel, MonObj.comp_one]
  have key' := congrArg (fun f ↦ Over.Hom.left f) key
  simp only [φ, Over.comp_left, Over.homMk_left, Over.mkIdTerminal_from_left] at key'
  simpa [mumfordAddition, unitSection] using key'

lemma negSection_pointMap_fst {T : Over S} (x : T ⟶ A.X) :
    negSection A x ≫ (relativeSpace A.X.hom).map x ≫ pullback.fst A.X.hom A.X.hom = x.left := by
  simp [relativeSpace, Over.pullback, negSection]

lemma negSection_pointMap_snd {T : Over S} (x : T ⟶ A.X) :
    negSection A x ≫ (relativeSpace A.X.hom).map x ≫ pullback.snd A.X.hom A.X.hom =
      (x⁻¹).left := by
  simp [relativeSpace, Over.pullback, negSection]

omit P in
lemma group_pullback_pullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Langlands.AlgebraicGeometry.Picard.Group Z) :
    Langlands.AlgebraicGeometry.Picard.Group.pullback f
        (Langlands.AlgebraicGeometry.Picard.Group.pullback g a) =
      Langlands.AlgebraicGeometry.Picard.Group.pullback (f ≫ g) a := by
  rw [Langlands.AlgebraicGeometry.Picard.Group.pullback_comp]
  rfl

section Field

variable (k : Type u) [Field k]
  (A : AbelianScheme (Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))) (W : DualData A)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Over a field, restricting the class of `x ≫ φ_L` along the section `t ↦ (t, -x t)` gives
`-(x^*[L] + (-x)^*[L])`. -/
lemma pullback_negSection_pointClass_mumford (L : LineBundle A.X.left)
    (B : LineBundle (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (evaluationB : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj) B.obj ≅
      structureSheaf (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (M : LineBundle A.X.left)
    (evaluation : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
      (unitSection_comp A) L B evaluationB).obj.carrier M.obj ≅ structureSheaf A.X.left)
    {T : Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))} (x : T ⟶ A.X) :
    Langlands.AlgebraicGeometry.Picard.Group.pullback (negSection A x)
        (pointClass P A W (x ≫ mumfordSchemeMapOfLineBundle P.preservation A L B evaluationB M
          evaluation P.square W.hasDual)) =
      -(((LineBundle.pullback x.left).obj L).classOf +
        ((LineBundle.pullback (x⁻¹).left).obj L).classOf) := by
  have hL0 : Langlands.AlgebraicGeometry.Picard.Group.pullback (unitSection A) L.classOf = 0 := by
    rw [Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf,
      ← LineBundle.classOf_trivial]
    exact (LineBundle.classOf_eq_iff _ _).2 ⟨(fieldLineBundleTriviality k _).some⟩
  have h₁ : Langlands.AlgebraicGeometry.Picard.Group.pullback (negSection A x)
      (Langlands.AlgebraicGeometry.Picard.Group.pullback ((relativeSpace A.X.hom).map x)
        (Langlands.AlgebraicGeometry.Picard.Group.pullback (mumfordAddition A) L.classOf)) =
      0 := by
    rw [group_pullback_pullback]
    erw [group_pullback_pullback]
    rw [Category.assoc,
      negSection_pointMap_addition, ← group_pullback_pullback, hL0, map_zero]
  have h₂ : Langlands.AlgebraicGeometry.Picard.Group.pullback (negSection A x)
      (Langlands.AlgebraicGeometry.Picard.Group.pullback ((relativeSpace A.X.hom).map x)
        (Langlands.AlgebraicGeometry.Picard.Group.pullback
          (pullback.fst A.X.hom A.X.hom) L.classOf)) =
      ((LineBundle.pullback x.left).obj L).classOf := by
    rw [group_pullback_pullback]
    erw [group_pullback_pullback]
    rw [Category.assoc,
      negSection_pointMap_fst, Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf]
  have h₃ : Langlands.AlgebraicGeometry.Picard.Group.pullback (negSection A x)
      (Langlands.AlgebraicGeometry.Picard.Group.pullback ((relativeSpace A.X.hom).map x)
        (Langlands.AlgebraicGeometry.Picard.Group.pullback
          (pullback.snd A.X.hom A.X.hom) L.classOf)) =
      ((LineBundle.pullback (x⁻¹).left).obj L).classOf := by
    rw [group_pullback_pullback]
    erw [group_pullback_pullback]
    rw [Category.assoc,
      negSection_pointMap_snd, Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf]
  rw [pointClass_comp, pointClass_mumfordSchemeMapOfLineBundle, classOf_mumfordFamily P k A]
  simp only [map_sub]
  erw [h₁, h₂, h₃]
  abel

end Field

end Langlands.AbelianScheme.MumfordPicardClass
