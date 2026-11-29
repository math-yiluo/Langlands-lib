import Langlands.Geometry.Analytic.SchemeAnalytificationLocalizedFunctor
import Langlands.Geometry.Analytic.AffineAnalytificationScalarExtension
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Algebraic base change of the schemes and affine presentations used in analytification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Analytic

open AffineAnalytification (baseChangePresentation)

namespace SchemeAnalytification

variable (K L : Type u) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [Algebra K L]

/-- The actual algebraic base-change functor on the separated locally finite
 type schemes used by localized analytification. -/
def separatedOverBaseChange : (separatedLocallyFiniteTypeOver K).FullSubcategory ⥤
    (separatedLocallyFiniteTypeOver L).FullSubcategory :=
  (separatedLocallyFiniteTypeOver L).lift
    ((separatedLocallyFiniteTypeOver K).ι ⋙ Over.pullback (Spec.algebraMap K L)) (by
    intro X
    let : LocallyOfFiniteType X.obj.hom := X.property.1
    let : IsSeparated X.obj.hom := X.property.2
    exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd X.obj.hom (Spec.algebraMap K L))),
      inferInstanceAs (IsSeparated (pullback.snd X.obj.hom (Spec.algebraMap K L)))⟩)

end SchemeAnalytification

namespace AffineSchemeAnalytification.Presentation

variable {K : Type u} [NontriviallyNormedField K] (L : Type u) [NontriviallyNormedField L]
  [NormedAlgebra K L] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of K)}
  {A : Type u} [CommRing A] [Algebra K A] (C : Presentation f A)

private def overIso : Over.mk f ≅ Over.mk (Spec.algebraMap K A) :=
  Over.isoMk C.schemeIso C.over_base

private def schemePullbackIso : pullback f (Spec.algebraMap K L) ≅
    pullback (Spec.algebraMap K A) (Spec.algebraMap K L) :=
  (Over.forget (Spec (CommRingCat.of L))).mapIso
    ((Over.pullback (Spec.algebraMap K L)).mapIso C.overIso)

private theorem schemePullbackIso_fst :
    (C.schemePullbackIso L).hom ≫ pullback.fst (Spec.algebraMap K A) (Spec.algebraMap K L) =
      pullback.fst f (Spec.algebraMap K L) ≫ C.schemeIso.hom := by
  change (pullback.lift (pullback.fst f (Spec.algebraMap K L) ≫ C.schemeIso.hom)
      (pullback.snd f (Spec.algebraMap K L)) _) ≫ _ = _
  exact pullback.lift_fst _ _ _

private theorem schemePullbackIso_snd :
    (C.schemePullbackIso L).hom ≫ pullback.snd (Spec.algebraMap K A) (Spec.algebraMap K L) =
      pullback.snd f (Spec.algebraMap K L) :=
  Over.w (((Over.pullback (Spec.algebraMap K L)).mapIso C.overIso).hom)

/-- The actual pullback of an affine presentation has the tensor-product
 polynomial presentation and its canonical spectrum identification. -/
def baseChange : Presentation (pullback.snd f (Spec.algebraMap K L)) (L ⊗[K] A) where
  polynomialPresentation := baseChangePresentation K L C.polynomialPresentation
  schemeIso := C.schemePullbackIso L ≪≫ pullbackSymmetry (Spec.algebraMap K A) (Spec.algebraMap K L) ≪≫
    pullbackSpecIso K L A
  over_base := by
    simp only [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst',
      pullbackSymmetry_hom_comp_fst, schemePullbackIso_snd]

/-- Under the affine presentation the projection to the original scheme is
 induced by the second tensor inclusion. -/
@[reassoc]
theorem baseChange_schemeIso_hom_fst :
    (C.baseChange L).schemeIso.hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom) =
      pullback.fst f (Spec.algebraMap K L) ≫ C.schemeIso.hom := by
  unfold baseChange
  simp only [Iso.trans_hom, Category.assoc]
  have h := congrArg (fun g => (C.schemePullbackIso L).hom ≫
    (pullbackSymmetry (Spec.algebraMap K A) (Spec.algebraMap K L)).hom ≫ g)
      (pullbackSpecIso_hom_snd K L A)
  exact h.trans (by simp only [pullbackSymmetry_hom_comp_snd, schemePullbackIso_fst])

variable {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of K)}
  {B : Type u} [CommRing B] [Algebra K B] (D : Presentation g B)

/-- Affine scheme maps in chosen polynomial presentations base change by
tensoring their actual coordinate-algebra maps. -/
theorem baseChange_schemeIso_natural (m : Y ⟶ X) (hm : m ≫ f = g) (a : A →ₐ[K] B)
    (h : m ≫ C.schemeIso.hom = D.schemeIso.hom ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) :
    ((Over.pullback (Spec.algebraMap K L)).map
        (Over.homMk m hm : Over.mk g ⟶ Over.mk f)).left ≫ (C.baseChange L).schemeIso.hom =
      (D.baseChange L).schemeIso.hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id L L) a).toRingHom) := by
  let p := (Over.pullback (Spec.algebraMap K L)).map (Over.homMk m hm : Over.mk g ⟶ Over.mk f)
  let aL := Algebra.TensorProduct.map (AlgHom.id L L) a
  let T := pullbackSpecIso K L A
  have hsnd : p.left ≫ pullback.snd f (Spec.algebraMap K L) =
      pullback.snd g (Spec.algebraMap K L) := Over.w p
  have hfst : p.left ≫ pullback.fst f (Spec.algebraMap K L) =
      pullback.fst g (Spec.algebraMap K L) ≫ m := by
    change pullback.lift (pullback.fst g (Spec.algebraMap K L) ≫ m)
      (pullback.snd g (Spec.algebraMap K L)) _ ≫ _ = _
    exact pullback.lift_fst _ _ _
  have hbase : Spec.map (CommRingCat.ofHom aL.toRingHom) ≫ Spec.algebraMap L (L ⊗[K] A) =
      Spec.algebraMap L (L ⊗[K] B) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext l
    exact aL.commutes l
  let inclA := (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom
  let inclB := (Algebra.TensorProduct.includeRight : B →ₐ[K] L ⊗[K] B).toRingHom
  have halg : Spec.map (CommRingCat.ofHom aL.toRingHom) ≫ Spec.map (CommRingCat.ofHom inclA) =
      Spec.map (CommRingCat.ofHom inclB) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact Algebra.TensorProduct.map_tmul (AlgHom.id L L) a 1 x
  apply (cancel_mono T.inv).mp
  apply pullback.hom_ext
  · simp only [T, Category.assoc, pullbackSpecIso_inv_fst']
    rw [(C.baseChange L).over_base, hbase, (D.baseChange L).over_base]
    exact hsnd
  · simp only [T, Category.assoc, pullbackSpecIso_inv_snd]
    change p.left ≫ (C.baseChange L).schemeIso.hom ≫ Spec.map (CommRingCat.ofHom inclA) =
      (D.baseChange L).schemeIso.hom ≫ Spec.map (CommRingCat.ofHom aL.toRingHom) ≫
        Spec.map (CommRingCat.ofHom inclA)
    rw [baseChange_schemeIso_hom_fst L C, halg, baseChange_schemeIso_hom_fst_assoc L D,
      reassoc_of% hfst, h]

end AffineSchemeAnalytification.Presentation
end Langlands.Analytic
