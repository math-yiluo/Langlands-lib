import Langlands.Ngo.Local.CentralReduction
import Langlands.GroupScheme.AlgebraicallyClosedComponentProof
import Langlands.GroupScheme.Descent.Data

/-! # Constant lifts along a split geometric specialization -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Descent
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {C S : Scheme.{u}} {K R : Type u} [Field K] [CommRing R] [Algebra R K]

private theorem injective_on_components {G H : GroupScheme S} (e : G ≅ H) :
    Function.Injective e.hom.hom.hom.left.continuous.connectedComponentsMap := by
  have h : Function.LeftInverse e.inv.hom.hom.left.continuous.connectedComponentsMap
      e.hom.hom.hom.left.continuous.connectedComponentsMap := by
    intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    change _root_.ConnectedComponents.mk ((e.hom ≫ e.inv).hom.hom.left x) = _
    rw [e.hom_inv_id]
    rfl
  exact h.injective

omit [Algebra R K] in
private theorem reduction_fst (a : Spec (.of R) ⟶ C) (s : Spec (.of K) ⟶ Spec (.of R))
    (J : GroupScheme C) (x : rationalPoints ((baseChange a).obj J)) :
    let e := pullbackComparison a s (s ≫ a) rfl J
    (baseChangeBasePointsEquiv (s ≫ a) J
        (baseChangeSectionHom s _ x ≫ e.hom.hom.hom)).left =
      s ≫ (baseChangeBasePointsEquiv a J x).left := by
  intro e
  rw [baseChangeBasePointsEquiv_left, Over.comp_left, Category.assoc,
    pullbackComparison_hom_fst, ← Category.assoc, baseChangeSectionHom_fst,
    Category.assoc, baseChangeBasePointsEquiv_left]

private theorem map_fst (b : Spec (.of K) ⟶ C) {W J : GroupScheme C} (f : W ⟶ J)
    (y : rationalPoints ((baseChange b).obj W)) :
    (baseChangeBasePointsEquiv b J (y ≫ ((baseChange b).map f).hom.hom)).left =
      (baseChangeBasePointsEquiv b W y).left ≫ f.hom.hom.left := by
  rw [baseChangeBasePointsEquiv_left, Over.comp_left, Category.assoc,
    baseChangeBasePointsEquiv_left, Category.assoc]
  exact congrArg (fun l => y.left ≫ l) (pullback.lift_fst _ _ _)

/-- A retraction onto the specified geometric point gives lifts from the constant
source. Their images meet every reduction component if the fibre map is
surjective on connected components. -/
theorem geometric_reduction [IsAlgClosed K] (p : C ⟶ S) (l : Spec (.of K) ⟶ S)
    (a : Spec (.of R) ⟶ C) (u : Spec (.of R) ⟶ Spec (.of K)) (ha : a ≫ p = u ≫ l)
    (hu : Spec.algebraMap R K ≫ u = 𝟙 _) {Z : GroupScheme S} [LocallyOfFiniteType Z.X.hom]
    {J : GroupScheme C} [Smooth ((baseChange a).obj J).X.hom]
    [IsAffineHom ((baseChange a).obj J).X.hom] (f : (baseChange p).obj Z ⟶ J)
    (hf : Function.Surjective
      ((baseChange (Spec.algebraMap R K ≫ a)).map f).hom.hom.left.continuous.connectedComponentsMap) :
    ∃ sec : (Over.mk l ⟶ Z.X) → rationalPoints ((baseChange a).obj J),
      Function.Surjective (reductionComponent K _ ∘ sec) ∧
      ∀ x, ∃ t : Over.mk a ⟶ ((baseChange p).obj Z).X,
        baseChangeBasePointsEquiv a J (sec x) = t ≫ f.hom.hom ∧
        t.left ≫ pullback.fst Z.X.hom p = u ≫ x.left := by
  let s := Spec.algebraMap R K
  let b := s ≫ a
  let G := (baseChange a).obj J
  let W := (baseChange p).obj Z
  let L := (baseChange s).obj G
  let e := pullbackComparison a s b rfl J
  let t (x : Over.mk l ⟶ Z.X) : Over.mk a ⟶ W.X :=
    Over.homMk (pullback.lift (u ≫ x.left) a (by rw [Category.assoc, Over.w, ha]; rfl))
      (pullback.lift_snd _ _ _)
  let sec (x : Over.mk l ⟶ Z.X) := (baseChangeBasePointsEquiv a J).symm (t x ≫ f.hom.hom)
  have hs (x) : baseChangeBasePointsEquiv a J (sec x) = t x ≫ f.hom.hom :=
    MulEquiv.apply_symm_apply _ _
  have ht (x) : (t x).left ≫ pullback.fst Z.X.hom p = u ≫ x.left := pullback.lift_fst _ _ _
  refine ⟨sec, ?_, fun x => ⟨t x, hs x, ht x⟩⟩
  intro c
  have : LocallyOfFiniteType ((baseChange b).obj W).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (pullback.snd Z.X.hom p) b))
  obtain ⟨d, hd⟩ := hf (e.hom.hom.hom.left.continuous.connectedComponentsMap
    (rationalComponentEmbedding L c))
  obtain ⟨y, rfl⟩ := pointComponent_surjective_of_isAlgClosed ((baseChange b).obj W) d
  let w := baseChangeBasePointsEquiv b W y
  have hw : w.left ≫ pullback.snd Z.X.hom p = b := Over.w w
  let x : Over.mk l ⟶ Z.X := Over.homMk (w.left ≫ pullback.fst Z.X.hom p) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw]
    unfold b
    rw [Category.assoc, ha, ← Category.assoc, hu]
    exact Category.id_comp l)
  have htx : s ≫ (t x).left = w.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, ht, ← Category.assoc, hu, Category.id_comp]
      rfl
    · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (Over.w (t x))).trans hw.symm)
  refine ⟨x, (rationalComponentEmbedding L).injective (injective_on_components e ?_)⟩
  have hx : baseChangeSectionHom s G (sec x) ≫ e.hom.hom.hom =
      y ≫ ((baseChange b).map f).hom.hom := by
    apply (baseChangeBasePointsEquiv b J).injective
    apply Over.OverMorphism.ext
    rw [map_fst, reduction_fst, hs, Over.comp_left, ← Category.assoc, htx]
  rw [← hd]
  exact congrArg (pointComponent ((baseChange b).obj J)) hx

end Langlands.Ngo.Local
