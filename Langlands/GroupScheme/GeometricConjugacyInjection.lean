import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Mathlib.Algebra.Group.Conj

/-! # Detecting geometric conjugacy over a nonzero algebra -/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.GroupScheme

/-- A lift after extending an algebraically closed field to a nonzero test algebra
implies a lift over the field for a locally finite type morphism. -/
private theorem lift_of_lift_after_extension
    {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {B : CommAlgCat.{u} (CommRingCat.of k)} [Nontrivial B] (f : CommAlgCat.of k K ⟶ B)
    {X Y : Over (Spec (CommRingCat.of k))} (p : X ⟶ Y) [LocallyOfFiniteType p.left]
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y)
    (z : (algSpec (CommRingCat.of k)).obj (op B) ⟶ X)
    (hz : z ≫ p = (algSpec (CommRingCat.of k)).map f.op ≫ y) :
    ∃ x, x ≫ p = y := by
  have hy : y.left (IsLocalRing.closedPoint K) ∈ Set.range p.left := by
    obtain ⟨b⟩ : Nonempty ((algSpec (CommRingCat.of k)).obj (op B)).left :=
      inferInstanceAs (Nonempty (Spec (CommRingCat.of B)))
    refine ⟨z.left b, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hz, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact congrArg y.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  obtain ⟨x, hx⟩ := exists_rationalPoint_lift_of_mem_range p.left y.left hy
  have h : x ≫ X.hom = ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom := by
    rw [← Over.w p, ← Category.assoc, hx]
    exact Over.w y
  exact ⟨Over.homMk x h, Over.OverMorphism.ext hx⟩

/-- Extension from an algebraically closed field to a nonzero algebra detects
conjugacy of points of any group scheme locally of finite type over the base field. -/
theorem conjClassesMap_injective_of_isAlgClosed
    (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType H.X.hom] (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (B : CommAlgCat.{u} (CommRingCat.of k)) [Nontrivial B]
    (f : CommAlgCat.of k K ⟶ B) : Function.Injective (ConjClasses.map (H.affinePointMap f)) := by
  intro a b
  obtain ⟨x, rfl⟩ := a.exists_rep
  obtain ⟨y, rfl⟩ := b.exists_rep
  change ConjClasses.mk (H.affinePointMap f x) = ConjClasses.mk (H.affinePointMap f y) → _
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  rintro ⟨g, hg⟩
  let p : H.X ⊗ H.X ⟶ H.X ⊗ H.X :=
    lift (fst _ _ * snd _ _ * (fst _ _)⁻¹) (snd _ _)
  have : LocallyOfFiniteType (p.left ≫ (H.X ⊗ H.X).hom) := by
    rw [Over.w, Over.tensorObj_hom]
    infer_instance
  have : LocallyOfFiniteType p.left := locallyOfFiniteType_of_comp p.left (H.X ⊗ H.X).hom
  obtain ⟨w, hw⟩ := lift_of_lift_after_extension f p (lift y x)
    (lift g (H.affinePointMap f x)) (by
      simp only [p, comp_lift, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, hg]
      rfl)
  have h₁ := congrArg (· ≫ fst H.X H.X) hw
  have h₂ := congrArg (· ≫ snd H.X H.X) hw
  simp only [p, Category.assoc, lift_fst, lift_snd, MonObj.comp_mul, GrpObj.comp_inv] at h₁ h₂
  exact ⟨w ≫ fst H.X H.X, h₂ ▸ h₁⟩

end Langlands.GroupScheme
