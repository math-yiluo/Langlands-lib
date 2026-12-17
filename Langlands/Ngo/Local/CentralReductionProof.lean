import Langlands.Ngo.Local.CentralReduction
import Langlands.GroupScheme.AlgebraicallyClosedComponentProof
import Langlands.GroupScheme.Descent.Data

/-! # Constant representatives of the reduction components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Descent
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem extend_section {S C : Scheme.{u}} (p : C ⟶ S) (b : S ⟶ C)
    (h : b ≫ p = 𝟙 _) (Z : GroupScheme S) :
    Function.Surjective ((baseChangeSectionHom b ((baseChange p).obj Z)).comp
      (baseChangeSectionHom p Z)) := by
  intro y
  let w := baseChangeBasePointsEquiv b ((baseChange p).obj Z) y
  have hw : w.left ≫ pullback.snd Z.X.hom p = b := w.w
  let x : Over.mk (𝟙 S) ⟶ Z.X :=
    Over.homMk (w.left ≫ pullback.fst Z.X.hom p) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hw, h]
      rfl)
  refine ⟨x, ?_⟩
  apply (baseChangeBasePointsEquiv b ((baseChange p).obj Z)).injective
  apply Over.OverMorphism.ext
  change (baseChangeBasePointsEquiv b _ (baseChangeSectionHom b _
    (baseChangeSectionHom p Z x))).left = w.left
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeSectionHom_fst, ← Category.assoc, h, Category.id_comp]
    rfl
  · have hx : (baseChangeSectionHom p Z x).left ≫ pullback.snd Z.X.hom p = 𝟙 _ :=
      (baseChangeSectionHom p Z x).w
    rw [Category.assoc, hx]
    exact (Category.comp_id b).trans hw.symm

set_option backward.isDefEq.respectTransparency false in
private theorem compare_section {S T U : Scheme.{u}} (a : T ⟶ S) (s : U ⟶ T)
    (b : U ⟶ S) (h : s ≫ a = b) (J : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ J.X) :
    baseChangeSectionHom s _ (baseChangeSectionHom a J x) ≫
      (pullbackComparison a s b h J).hom.hom.hom = baseChangeSectionHom b J x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, pullbackComparison_hom_fst, ← Category.assoc,
      baseChangeSectionHom_fst, Category.assoc, baseChangeSectionHom_fst,
      ← Category.assoc, h, baseChangeSectionHom_fst]
  · exact (Over.w _).trans (Over.w _).symm

private theorem injective_components {S : Scheme.{u}} {G H : GroupScheme S}
    (e : G ≅ H) : Function.Injective e.hom.hom.hom.left.continuous.connectedComponentsMap := by
  have h : e.hom.hom.hom.left ≫ e.inv.hom.hom.left = 𝟙 _ := by
    change (e.hom ≫ e.inv).hom.hom.left = _
    rw [e.hom_inv_id]
    rfl
  have hinv : Function.LeftInverse e.inv.hom.hom.left.continuous.connectedComponentsMap
      e.hom.hom.hom.left.continuous.connectedComponentsMap := by
    intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    change _root_.ConnectedComponents.mk ((e.hom.hom.hom.left ≫ e.inv.hom.hom.left) x) = _
    rw [h]
    rfl
  exact hinv.injective

theorem centralReduction : CentralReductionStatement.{u} := by
  intro K R _ _ _ _ C p a b ha hb Z _ J _ _ z hz
  let s := Spec.algebraMap R K
  let G := (baseChange a).obj J
  let S := (baseChange s).obj G
  let e := pullbackComparison a s b ha J
  let W := (baseChange b).obj ((baseChange p).obj Z)
  let _ : LocallyOfFiniteType W.X.hom := by
    change LocallyOfFiniteType (pullback.snd (pullback.snd Z.X.hom p) b)
    infer_instance
  intro c
  obtain ⟨d, hd⟩ := hz
    (e.hom.hom.hom.left.continuous.connectedComponentsMap (rationalComponentEmbedding S c))
  obtain ⟨y, rfl⟩ := pointComponent_surjective_of_isAlgClosed W d
  obtain ⟨x, rfl⟩ := extend_section p b hb Z y
  refine ⟨x, (rationalComponentEmbedding S).injective (injective_components e ?_)⟩
  have hx : baseChangeSectionHom s G (constantSection p a z x) ≫ e.hom.hom.hom =
      baseChangeSectionHom b _ (baseChangeSectionHom p Z x) ≫
        ((baseChange b).map z).hom.hom := by
    change baseChangeSectionHom s G
      (baseChangeSectionHom a _ (baseChangeSectionHom p Z x) ≫ ((baseChange a).map z).hom.hom)
        ≫ e.hom.hom.hom = _
    rw [← baseChangeSectionHom_naturality, ← baseChangeSectionHom_naturality]
    exact compare_section a s b ha J _
  rw [← hd]
  exact congrArg (pointComponent ((baseChange b).obj J)) hx

end Langlands.Ngo.Local
