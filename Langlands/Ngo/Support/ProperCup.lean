import Langlands.CategoryTheory.ShiftedEnd
import Langlands.Geometry.Perverse.Basic
import Langlands.Ngo.Counting.GeometricCompact
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Pullback on shifted endomorphisms of the constant unit -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance cupAdditive : ∀ i : ℤ, (shiftFunctor (Db ℓ X.left) i).Additive := by
  intro i
  infer_instance

/-- The total ring of cohomology of the constant unit, by shifted composition. -/
abbrev cupRing := ShiftedEnd (𝟙_ (Db ℓ X.left))

/-- The degree `i` part of the ring. -/
abbrev cupGroup (i : ℤ) := ShiftedHom (𝟙_ (Db ℓ X.left)) (𝟙_ (Db ℓ X.left)) i

variable {X} {Y : Over (Spec (.of K))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Derived pullback as a unital ring map. -/
def cupPullback (h : Y ⟶ X) : cupRing ℓ X →+* cupRing ℓ Y :=
  ShiftedEnd.map (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)
    (Functor.Monoidal.εIso _).symm

/-- Derived pullback in a single degree. -/
def cupMap (i : ℤ) (h : Y ⟶ X) : cupGroup ℓ X i →+ cupGroup ℓ Y i :=
  ShiftedEnd.onDegree (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)
    (Functor.Monoidal.εIso _).symm i

variable (X)

/-- Shift the source down instead of shifting the target up. -/
def cupShift (i : ℤ) : cupGroup ℓ X i ≃+
    ((𝟙_ (Db ℓ X.left)) ⟦-i⟧ ⟶ 𝟙_ (Db ℓ X.left)) :=
  by
    let e := shiftEquiv' (Db ℓ X.left) (-i) i (neg_add_cancel i)
    letI : e.functor.Additive := cupAdditive ℓ X (-i)
    exact (e.toAdjunction.homAddEquiv (𝟙_ _) (𝟙_ _)).symm

/-- Comparison on the source of a cohomology class. -/
def cupSource (i : ℤ) :
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint X)).obj
        ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧) ≅ (𝟙_ (Db ℓ X.left)) ⟦-i⟧ :=
  let F := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint X)
  (F.commShiftIso (-i)).app (𝟙_ _) ≪≫
    (shiftFunctor _ (-i)).mapIso (Functor.Monoidal.εIso F).symm

variable (P : Over (Spec (.of K))) [IsProper P.hom]

/-- Compare to the compactly supported group by proper adjunction. -/
def properCupEquiv (i : ℤ) : cupGroup ℓ P i ≃+ compactGroup ℓ P i := by
  letI : IsProper (toPoint P).left := by rw [toPoint_left]; infer_instance
  let adj := boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint P)
  let a := adj.homAddEquiv ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧) (𝟙_ _)
  let b : ((𝟙_ (Db ℓ P.left)) ⟦-i⟧ ⟶ 𝟙_ (Db ℓ P.left)) ≃+
      ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint P)).obj
        ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧) ⟶ 𝟙_ (Db ℓ P.left)) :=
    { (cupSource ℓ P i).symm.homCongr (Iso.refl _) with
      map_add' := by intros; simp [Preadditive.comp_add] }
  let e : ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧).obj ≅ shiftedUnit ℓ K (-i) :=
    ((ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι.commShiftIso (-i)).app (𝟙_ _)
  let c : ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧ ⟶ compactUnit ℓ P) ≃+ compactGroup ℓ P i :=
    { toFun := fun x => gradedHomMk ℓ K (e.inv ≫ x.hom)
      invFun := fun x => ⟨e.hom ≫ gradedHomHom ℓ K x⟩
      left_inv := by
        intro x
        ext1
        exact e.hom_inv_id_assoc x.hom
      right_inv := by
        intro x
        exact congrArg (gradedHomMk ℓ K) (e.inv_hom_id_assoc (gradedHomHom ℓ K x))
      map_add' := by
        intro x y
        exact congrArg (gradedHomMk ℓ K) (Preadditive.comp_add _ _ _ e.inv x.hom y.hom) }
  exact (cupShift ℓ P i).trans (b.trans (a.trans c))

/-- Pullback is functorial as a graded ring map. For proper schemes the
comparison by adjunction identifies it degreewise with compact pullback. -/
def ProperCupStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)],
    (∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
        [IsSeparated X.hom],
      cupPullback ℓ (𝟙 X) = RingHom.id (cupRing ℓ X) ∧
      ∀ (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
          [IsSeparated Y.hom] (h : Y ⟶ X),
        (∀ (i : ℤ) (x : cupGroup ℓ X i),
          cupPullback ℓ h (ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) i x) =
            ShiftedEnd.incl (𝟙_ (Db ℓ Y.left)) i (cupMap ℓ i h x)) ∧
        ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
            [IsSeparated Z.hom] (g : Z ⟶ Y),
          cupPullback ℓ (g ≫ h) = (cupPullback ℓ g).comp (cupPullback ℓ h)) ∧
    ∀ (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom] (h : Y ⟶ X)
      [IsProper h.left] (i : ℤ) (x : cupGroup ℓ X i),
      properCupEquiv ℓ Y i (cupMap ℓ i h x) = compactMap ℓ i h (properCupEquiv ℓ X i x)

end Langlands.Ngo.Support
