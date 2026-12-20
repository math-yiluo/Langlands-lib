import Langlands.Ngo.Support.CupScalar
import WeilConjectures.PoincareDuality.Poincare
import WeilConjectures.TraceFormula.Basic

/-! # The smooth trace as a functional on the cup ring -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)]

/-- A trivialization of a nonnegative Tate twist with shift `i`. -/
abbrev CupTateIso (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ) (i : ℤ) :=
  boundedConstructibleTateTwist ℓ X d i ≅ (𝟙_ (Db ℓ X.left)) ⟦i⟧

variable (P : Over (Spec (.of K))) [IsProper P.hom] (d : ℕ)

/-- Untwisted ordinary cohomology to twisted compactly supported cohomology
via the chosen trivialization and proper adjunction. -/
def cupTateEquiv (i : ℤ) (t : CupTateIso ℓ P d i) : cupGroup ℓ P i ≃+
    (𝟙_ (Db ℓ (point K).left) ⟶ (boundedConstructibleLowerShriek ℓ (toPoint P)).obj
      (boundedConstructibleTateTwist ℓ P d i)) := by
  letI : IsProper (toPoint P).left := by rw [toPoint_left]; infer_instance
  let adj := boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint P)
  let F := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint P)
  let b : cupGroup ℓ P i ≃+ (F.obj (𝟙_ _) ⟶ boundedConstructibleTateTwist ℓ P d i) :=
    { (Functor.Monoidal.εIso F).homCongr t.symm with
      map_add' := by intros; simp [Preadditive.comp_add, Preadditive.add_comp] }
  exact b.trans (adj.homAddEquiv _ _)

/-- Compose classes with a trace to obtain endomorphisms. -/
def cupTraceEnd {C : Type*} [Category* C] [Preadditive C] {A B : C} (f : B ⟶ A) :
    (A ⟶ B) →+ End A where
  toFun x := .of (x ≫ f)
  map_zero' := congrArg End.of (Limits.zero_comp (f := f))
  map_add' x y := congrArg End.of (Preadditive.add_comp _ _ _ x y f)

/-- Project to degree `2d`, restore the twist and apply the smooth trace. -/
def cupTrace [IsSepClosed K] [SmoothOfRelativeDimension d (toPoint P).left]
    (t : CupTateIso ℓ P d (2 * d)) : cupRing ℓ P →+ PadicAlgCl ℓ :=
  (unitEndRingEquiv ℓ K).toAddEquiv.toAddMonoidHom.comp
    ((cupTraceEnd (AlgebraicGeometry.ProEtale.CondensedRing.trace ℓ (toPoint P) d)).comp
      ((cupTateEquiv ℓ P d _ t).toAddMonoidHom.comp
        (DFinsupp.evalAddMonoidHom (2 * (d : ℤ)))))

/-- Trivializations exist over separably closed fields. For every choice,
integration is linear, vanishes off the top degree, and takes the value one
on some top class whenever there is a rational point. -/
def CupTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)],
    (∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom] (d : ℕ) (i : ℤ), Nonempty (CupTateIso ℓ X d i)) ∧
    ∀ (P : Over (Spec (.of K))) [IsProper P.hom] (d : ℕ)
      [SmoothOfRelativeDimension d (toPoint P).left] (t : CupTateIso ℓ P d (2 * d)),
      (∀ (c : PadicAlgCl ℓ) (x : cupRing ℓ P),
        cupTrace ℓ P d t (cupScalar ℓ P c * x) = c * cupTrace ℓ P d t x) ∧
      (∀ (i : ℤ), i ≠ 2 * (d : ℤ) → ∀ x : cupGroup ℓ P i,
        cupTrace ℓ P d t (ShiftedEnd.incl _ i x) = 0) ∧
      ∀ _ : point K ⟶ P, ∃ x : cupGroup ℓ P (2 * d),
        cupTrace ℓ P d t (ShiftedEnd.incl _ (2 * d) x) = 1

end Langlands.Ngo.Support
