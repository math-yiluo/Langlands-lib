import Langlands.Endoscopy.Weighted.CoverResidueIsogeny
import Langlands.GroupScheme.IntegralModelReduction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Group.Affine

/-! # Coordinates on a finite étale fibre over a section -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverProduct

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type u} [CommRing R] {k : Type u} [CommRing k] [Algebra R k]

section Affine

variable {X : Over (Spec (CommRingCat.of R))} {B : CommAlgCat R}
    (e : (algSpec (CommRingCat.of R)).obj (op B) ≅ X)

/-- Coordinates for points of an affine scheme with a fixed presentation. -/
private def coords (A : Type u) [CommRing A] [Algebra R A] :
    ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶ X) ≃ (B →ₐ[R] A) where
  toFun x := (algSpec.fullyFaithful.preimage (x ≫ e.inv)).unop.hom
  invFun f := (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op ≫ e.hom
  left_inv x := by simp
  right_inv f := by
    change (algSpec.fullyFaithful.preimage
      ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op ≫ e.hom ≫ e.inv)).unop.hom = f
    simp

private theorem coords_comp (r : R →ₐ[R] k)
    (x : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R)) ⟶ X) :
    coords e k ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom r).op ≫ x) = r.comp (coords e R x) := by
  have h : CommAlgCat.ofHom (coords e k ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom r).op ≫ x)) =
      CommAlgCat.ofHom (r.comp (coords e R x)) := by
    apply Quiver.Hom.op_inj
    apply (algSpec.fullyFaithful (R := CommRingCat.of R)).map_injective
    simp [coords]
  exact congrArg CommAlgCat.Hom.hom h

private def sectionTest (X : Over (Spec (CommRingCat.of R))) :
    {s // s ≫ X.hom = 𝟙 _} ≃ ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R)) ⟶ X) where
  toFun s := Over.homMk s.val (by
    change _ = Spec.map (𝟙 (CommRingCat.of R))
    rw [s.property, Spec.map_id])
  invFun x := ⟨x.left, by
    rw [Over.w]; change Spec.map (𝟙 (CommRingCat.of R)) = _
    rw [Spec.map_id]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coords_etale [Etale X.hom] (e : (algSpec (CommRingCat.of R)).obj (op B) ≅ X) :
    Algebra.Etale R B := by
  have he : Etale (e.hom.left ≫ X.hom) := inferInstance
  rw [Over.w] at he
  change Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) at he
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at he
  exact RingHom.etale_algebraMap.mp he

end Affine

/-- A finite étale fibre, with a specified point modulo the coefficient map.
Equality after reduction is detected on the projection to the source scheme. -/
theorem fiberCoordinates {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (hfin : IsFinite f.left) (het : Etale f.left) (t : Over.mk (𝟙 _) ⟶ Y)
    (x₀ : Over.mk (𝟙 _) ⟶ X)
    (ht : Spec.algebraMap R k ≫ x₀.left ≫ f.left = Spec.algebraMap R k ≫ t.left) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.FormallyEtale R B ∧
      ∃ (d : {x : Over.mk (𝟙 _) ⟶ X // x ≫ f = t} ≃ (B →ₐ[R] R)) (b : B →ₐ[R] k),
        ∀ x, (Algebra.ofId R k).comp (d x) = b ↔
          Spec.algebraMap R k ≫ x.val.left = Spec.algebraMap R k ≫ x₀.left := by
  let r := Spec.algebraMap R k
  let P : Over (Spec (CommRingCat.of R)) := Over.mk (pullback.snd f.left t.left)
  have : IsFinite P.hom := inferInstanceAs (IsFinite (pullback.snd f.left t.left))
  have : Etale P.hom := inferInstanceAs (Etale (pullback.snd f.left t.left))
  obtain ⟨B, ⟨e⟩⟩ := (essImage_algSpec (G := P)).mpr (isAffine_of_isAffineHom P.hom)
  have := coords_etale e
  let s₀ : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R k)) ⟶ P :=
    Over.homMk (pullback.lift (r ≫ x₀.left) r (by rw [Category.assoc]; exact ht))
      (pullback.lift_snd ..)
  let a := (fiberSections f t).trans (sectionTest P)
  refine ⟨B.unop, inferInstance, inferInstance, inferInstance,
    a.trans (coords e R), coords e k s₀, ?_⟩
  intro x
  rw [Equiv.trans_apply, ← coords_comp, Equiv.apply_eq_iff_eq]
  have hf : (a x).left ≫ pullback.fst f.left t.left = x.val.left := pullback.lift_fst ..
  have hg : (a x).left ≫ pullback.snd f.left t.left = 𝟙 _ := pullback.lift_snd ..
  have hf₀ : s₀.left ≫ pullback.fst f.left t.left = r ≫ x₀.left := pullback.lift_fst ..
  have hg₀ : s₀.left ≫ pullback.snd f.left t.left = r := pullback.lift_snd ..
  constructor
  · intro h
    have h' : (r ≫ (a x).left) ≫ pullback.fst f.left t.left = s₀.left ≫ pullback.fst _ _ :=
      congrArg (fun w => w.left ≫ pullback.fst f.left t.left) h
    rwa [Category.assoc, hf, hf₀] at h'
  · intro h
    apply Over.OverMorphism.ext
    change r ≫ (a x).left = s₀.left
    apply pullback.hom_ext
    · rw [Category.assoc, hf, hf₀]; exact h
    · rw [Category.assoc, hg, hg₀]
      exact Category.comp_id r

end Langlands.Endoscopy.Weighted.RationalLie.CoverProduct
