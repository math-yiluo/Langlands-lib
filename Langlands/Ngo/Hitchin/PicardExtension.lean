import Langlands.Ngo.Hitchin.PicardProduct
import Langlands.GroupScheme.Loop.PicardExtension
import Mathlib.GroupTheory.Index

/-! # Change of structure group on Picard components -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {J K : CommGroupScheme X.left} (i : J ⟶ K) {S : Over (Spec (.of k))}

private lemma inv_naturality {C : Type*} [Category* C] {A B A' B' : C}
    (e : A ≅ A') (f : B ≅ B') {g : A ⟶ B} {g' : A' ⟶ B'}
    (h : g ≫ f.hom = e.hom ≫ g') : e.inv ≫ g = g' ≫ f.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- An extension of structure group in a family specializes to one on the curve. -/
def picardFiberAlong (s : Over.mk (𝟙 (Spec (.of k))) ⟶ S)
    {P : Fiber J.toGrp (family X S)} {Q : Fiber K.toGrp (family X S)}
    (a : Along ((baseChange (family X S).hom).map (CommGroupScheme.groupHom i)) P Q) :
    Along (CommGroupScheme.groupHom i) ((picardFiber X J s).obj P) ((picardFiber X K s).obj Q) :=
  let f := parameterFiber X s
  let φ := CommGroupScheme.groupHom i
  let b := (a.pullback f.left).changeGroup (groupComparison J.toGrp f)
    (groupComparison K.toGrp f) ((baseChange (𝟙 X.left)).map φ)
    (inv_naturality _ _ (Descent.pullbackComparison_naturality (family X S).hom f.left
      (𝟙 X.left) (Over.w f) φ))
  b.changeGroup (baseChangeIdIso J.toGrp) (baseChangeIdIso K.toGrp) φ
    (inv_naturality _ _ (((Functor.mapGrpNatIso Over.pullbackId) ≪≫
      Functor.mapGrpIdIso).hom.naturality φ))

variable [IsAffineHom J.X.hom] [IsAffineHom K.X.hom]
  [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]

set_option backward.isDefEq.respectTransparency.types false in
private theorem extendFamily (P : Fiber J.toGrp (family X S)) :
    ∃ Q : Fiber K.toGrp (family X S),
      Nonempty (Along ((baseChange (family X S).hom).map (CommGroupScheme.groupHom i)) P Q) := by
  let b := (family X S).hom
  let H := (baseChange b).obj J.toGrp
  let G := (baseChange b).obj K.toGrp
  have : IsAffineHom H.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    J.X.hom b ‹IsAffineHom J.X.hom›
  have : IsAffineHom G.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    K.X.hom b ‹IsAffineHom K.X.hom›
  have : Flat G.X.hom := MorphismProperty.pullback_snd (P := @Flat) K.X.hom b ‹Flat K.X.hom›
  have : LocallyOfFinitePresentation G.X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation)
      K.X.hom b ‹LocallyOfFinitePresentation K.X.hom›
  exact Along.exists_extension (H := H) (G := G) twistedTorsorStatement
    ((baseChange b).map (CommGroupScheme.groupHom i)) P

private def extendedClass (P : FppfTorsor J.toGrp) : picardComponents X K :=
  picardClass X K (Along.exists_extension twistedTorsorStatement
    (CommGroupScheme.groupHom i) P).choose

private theorem extendedClass_eq {P : FppfTorsor J.toGrp} {Q : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P Q) :
    extendedClass X i P = picardClass X K Q := by
  obtain ⟨b⟩ := (Along.exists_extension twistedTorsorStatement
    (CommGroupScheme.groupHom i) P).choose_spec
  obtain ⟨e, _⟩ := b.compare a (𝟙 P)
  exact picardClass_hom X K e

private theorem extendedClass_step (P R : FppfTorsor J.toGrp) (h : PicardStep X J P R) :
    extendedClass X i P = extendedClass X i R := by
  cases h with
  | @iso P R e =>
    obtain ⟨Q, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
    obtain ⟨T, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) R
    obtain ⟨f, _⟩ := a.compare b e.hom
    rw [extendedClass_eq X i a, extendedClass_eq X i b, picardClass_hom X K f]
  | @family S _ s t P =>
    obtain ⟨Q, ⟨a⟩⟩ := extendFamily X i P
    rw [extendedClass_eq X i (picardFiberAlong X i s a),
      extendedClass_eq X i (picardFiberAlong X i t a)]
    exact picardClass_family X K s t Q

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- Extension of structure group induces an additive map on components. -/
def picardComponentsMap : picardComponents X J →+ picardComponents X K where
  toFun := Quot.lift (extendedClass X i) (extendedClass_step X i)
  map_zero' := by
    let φ := CommGroupScheme.groupHom i
    let a : Along φ (FppfTorsor.trivial J.toGrp) (FppfTorsor.trivial K.toGrp) :=
      ⟨φ.hom.hom, fun h p => MonObj.mul_comp h p φ.hom.hom⟩
    exact extendedClass_eq X i a
  map_add' x y := by
    obtain ⟨P, rfl⟩ := picardClass_surjective X J x
    obtain ⟨R, rfl⟩ := picardClass_surjective X J y
    obtain ⟨Q, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
    obtain ⟨T, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) R
    obtain ⟨c, _⟩ := a.exists_product b (picardProduct X J P R) (picardProduct X K Q T)
    change extendedClass X i (picardProduct X J P R).Q = extendedClass X i P + extendedClass X i R
    rw [extendedClass_eq X i c, extendedClass_eq X i a, extendedClass_eq X i b,
      picardClass_product]

theorem picardComponentsMap_class {P : FppfTorsor J.toGrp} {Q : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P Q) :
    picardComponentsMap X i (picardClass X J P) = picardClass X K Q :=
  extendedClass_eq X i a

@[simp]
theorem picardComponentsMap_id (x : picardComponents X J) :
    picardComponentsMap X (𝟙 J) x = x := by
  obtain ⟨P, rfl⟩ := picardClass_surjective X J x
  exact picardComponentsMap_class X (𝟙 J) (Along.id P)

theorem picardComponentsMap_comp {L : CommGroupScheme X.left}
    [IsAffineHom L.X.hom] [Flat L.X.hom] [LocallyOfFinitePresentation L.X.hom]
    (j : K ⟶ L) (x : picardComponents X J) :
    picardComponentsMap X (i ≫ j) x = picardComponentsMap X j (picardComponentsMap X i x) := by
  obtain ⟨P, rfl⟩ := picardClass_surjective X J x
  obtain ⟨Q, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
  obtain ⟨R, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom j) Q
  rw [picardComponentsMap_class X i a, picardComponentsMap_class X j b]
  exact picardComponentsMap_class X (i ≫ j) (a.comp b)

theorem picardComponentsMap_surjective
    (h : ∀ Q : FppfTorsor K.toGrp, ∃ P : FppfTorsor J.toGrp,
      Nonempty (Along (CommGroupScheme.groupHom i) P Q)) :
    Function.Surjective (picardComponentsMap X i) := by
  intro x
  obtain ⟨Q, rfl⟩ := picardClass_surjective X K x
  obtain ⟨P, ⟨a⟩⟩ := h Q
  exact ⟨picardClass X J P, picardComponentsMap_class X i a⟩

theorem anisotropic_iff_of_picardComponentsMap
    (hs : Function.Surjective (picardComponentsMap X i))
    (hf : Finite (picardComponentsMap X i).ker) :
    Anisotropic X J ↔ Anisotropic X K := by
  unfold Anisotropic
  constructor
  · intro h
    exact Finite.of_surjective _ hs
  · intro h
    exact (picardComponentsMap X i).finite_iff_finite_ker_range.mpr ⟨hf, inferInstance⟩

end Langlands.Ngo.Hitchin
