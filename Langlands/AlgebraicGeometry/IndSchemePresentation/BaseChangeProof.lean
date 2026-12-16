import Langlands.AlgebraicGeometry.IndSchemePresentation.BaseChangeStatement
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Base change of sequential presentations: proof -/

universe u v

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace Langlands.IndSchemePresentation

namespace BaseChange

variable (k k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']

/-- The morphism `Spec k' → Spec k`. -/
noncomputable abbrev baseMap : Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

/-- The ring `k'` as a commutative `k`-algebra. -/
abbrev base : _root_.CommAlgCat.{u} (CommRingCat.of k) := _root_.CommAlgCat.of (CommRingCat.of k) k'

variable {k k'}

theorem spec_res_hom (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k'))) :
    ((algSpec (CommRingCat.of (base k k'))).obj (op A)).hom ≫ baseMap k k' =
      ((algSpec (CommRingCat.of k)).obj
        (op ((GroupScheme.SmoothNormalizer.res (base k k')).obj A))).hom := by
  rw [algSpec_obj_hom, algSpec_obj_hom]
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap k k'))
    (CommRingCat.ofHom (algebraMap k' A))).symm

theorem descend_w (X : Over (Spec (CommRingCat.of k)))
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k')))
    (y : (algSpec (CommRingCat.of (base k k'))).obj (op A) ⟶
      (Over.pullback (baseMap k k')).obj X) :
    y.left ≫ pullback.fst X.hom (baseMap k k') ≫ X.hom =
      ((algSpec (CommRingCat.of (base k k'))).obj (op A)).hom ≫ baseMap k k' := by
  rw [pullback.condition, ← Category.assoc]
  congr 1
  simpa using Over.w y

/-- A point over `k'` of the base change of `X` gives a point of `X` over `k`. -/
noncomputable def descend (X : Over (Spec (CommRingCat.of k)))
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k')))
    (y : (algSpec (CommRingCat.of (base k k'))).obj (op A) ⟶
      (Over.pullback (baseMap k k')).obj X) :
    (algSpec (CommRingCat.of k)).obj
        (op ((GroupScheme.SmoothNormalizer.res (base k k')).obj A)) ⟶ X :=
  Over.homMk (y.left ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).trans ((descend_w X A y).trans (spec_res_hom A)))

theorem descend_injective (X : Over (Spec (CommRingCat.of k)))
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k'))) :
    Function.Injective (descend X A) := by
  intro y₁ y₂ h
  ext1
  apply pullback.hom_ext
  · exact congrArg CommaMorphism.left h
  · have h₁ := Over.w y₁
    have h₂ := Over.w y₂
    simp only [Over.pullback_obj_hom] at h₁ h₂
    rw [h₁, h₂]

/-- A point of `X` over `k` lifts to a point over `k'` of the base change of `X`. -/
noncomputable def lift (X : Over (Spec (CommRingCat.of k)))
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k')))
    (z : (algSpec (CommRingCat.of k)).obj
        (op ((GroupScheme.SmoothNormalizer.res (base k k')).obj A)) ⟶ X) :
    (algSpec (CommRingCat.of (base k k'))).obj (op A) ⟶
      (Over.pullback (baseMap k k')).obj X :=
  Over.homMk (pullback.lift z.left ((algSpec (CommRingCat.of (base k k'))).obj (op A)).hom
    ((Over.w z).trans (spec_res_hom A).symm)) (pullback.lift_snd _ _ _)

theorem descend_lift (X : Over (Spec (CommRingCat.of k)))
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k')))
    (z : (algSpec (CommRingCat.of k)).obj
        (op ((GroupScheme.SmoothNormalizer.res (base k k')).obj A)) ⟶ X) :
    descend X A (lift X A z) = z := by
  ext1
  exact pullback.lift_fst _ _ _

theorem descend_step {X Y : Over (Spec (CommRingCat.of k))} (s : X ⟶ Y)
    (A : _root_.CommAlgCat.{u} (CommRingCat.of (base k k')))
    (y : (algSpec (CommRingCat.of (base k k'))).obj (op A) ⟶
      (Over.pullback (baseMap k k')).obj X) :
    descend Y A (y ≫ (Over.pullback (baseMap k k')).map s) = descend X A y ≫ s := by
  ext1
  exact (Category.assoc _ _ _).trans
    ((congrArg (y.left ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)

theorem descend_natural (X : Over (Spec (CommRingCat.of k)))
    {A B : _root_.CommAlgCat.{u} (CommRingCat.of (base k k'))} (f : A ⟶ B)
    (y : (algSpec (CommRingCat.of (base k k'))).obj (op A) ⟶
      (Over.pullback (baseMap k k')).obj X) :
    descend X B ((algSpec (CommRingCat.of (base k k'))).map f.op ≫ y) =
      (algSpec (CommRingCat.of k)).map ((GroupScheme.SmoothNormalizer.res (base k k')).map f).op ≫
        descend X A y := by
  ext1
  exact Category.assoc _ _ _

end BaseChange

open BaseChange in
/-- Proof of `Langlands.IndSchemePresentation.BaseChangeStatement`. -/
theorem baseChangeStatement : BaseChangeStatement.{u, v} := by
  intro k k' _ _ _ F P
  refine ⟨{
    X := fun n => (Over.pullback (baseMap k k')).obj (P.X n)
    step := fun n => (Over.pullback (baseMap k k')).map (P.step n)
    closed := fun n =>
      MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ (P.closed n)
    points := fun n A y => P.points n _ (descend (P.X n) A y)
    injective := fun n A y₁ y₂ h => descend_injective _ _ (P.injective n _ h)
    natural := fun n A B f y => by
      simp only [Functor.comp_map]
      rw [P.natural, descend_natural]
    compatible := fun n A y => by
      simp only
      rw [descend_step, P.compatible]
    exhaustive := fun A x => by
      obtain ⟨n, z, hz⟩ := P.exhaustive _ x
      exact ⟨n, lift _ A z, by simp only [descend_lift, hz]⟩ },
    fun n => ⟨Iso.refl _⟩, ?_, ?_⟩
  · intro h n
    exact (h n).baseChange _
  · intro h n
    obtain ⟨h₁, h₂⟩ := h n
    exact ⟨show LocallyOfFiniteType (pullback.snd _ _) from inferInstance,
      show QuasiCompact (pullback.snd _ _) from inferInstance⟩

end Langlands.IndSchemePresentation
