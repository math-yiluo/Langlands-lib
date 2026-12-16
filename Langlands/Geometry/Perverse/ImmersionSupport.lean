import Langlands.Geometry.Perverse.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar

/-! # Restricting the middle upper bound to locally closed subschemes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Derived pullback on bounded constructible complexes along any scheme morphism. -/
def pull (ℓ : ℕ) [Fact ℓ.Prime] {Y X : Scheme.{u}} (f : Y ⟶ X) : Db ℓ X ⥤ Db ℓ Y :=
  (ProEtale.boundedConstructible _).lift
    ((ProEtale.boundedConstructible _).ι ⋙ L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧))
    fun K ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ f K.obj K.property

/-- Immersions preserve the vanishing test at corresponding points and the middle
upper bound. A jointly surjective pair also reflects the upper bound. -/
def ImmersionSupportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u}) (j : Y ⟶ X) [IsImmersion j]
    (K : Db ℓ X),
    (∀ (y : Y) (q : ℤ), IsZero ((stalk ℓ X (j y) q).obj K) ↔
      IsZero ((stalk ℓ Y y q).obj ((pull ℓ j).obj K))) ∧
    (∀ n : ℤ, le ℓ X n K → le ℓ Y n ((pull ℓ j).obj K)) ∧
    ∀ (k : Type u) [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
      (Z : Scheme.{u}) (i : Z ⟶ X) [IsImmersion i],
      (∀ x : X, x ∈ Set.range j.base ∨ x ∈ Set.range i.base) →
      ∀ n : ℤ, le ℓ X n K ↔
        le ℓ Y n ((pull ℓ j).obj K) ∧ le ℓ Z n ((pull ℓ i).obj K)

end Langlands.Geometry.Perverse
