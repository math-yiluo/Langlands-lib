import Langlands.Geometry.Perverse.ImmersionSupport
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Constructible direct image over a possibly nonseparated target -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Preservation of bounded constructibility by the actual derived direct image. -/
def PushStable (ℓ : ℕ) [Fact ℓ.Prime] {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ K : Db ℓ Y, ProEtale.boundedConstructible (coeff ℓ X)
    ((R((f)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj)

/-- Restrict derived direct image to bounded constructible complexes. -/
def push (ℓ : ℕ) [Fact ℓ.Prime] {Y X : Scheme.{u}} (f : Y ⟶ X) (h : PushStable ℓ f) :
    Db ℓ Y ⥤ Db ℓ X :=
  (ProEtale.boundedConstructible _).lift
    ((ProEtale.boundedConstructible _).ι ⋙ R((f)_*⟦Profinite.padicAlgClRingObj ℓ⟧)) h

/-- The pullback and direct image adjunction induced by the ambient derived one. -/
def pullPush (ℓ : ℕ) [Fact ℓ.Prime] {Y X : Scheme.{u}} (f : Y ⟶ X) (h : PushStable ℓ f) :
    pull ℓ f ⊣ push ℓ f h :=
  Adjunction.restrictFullyFaithful
    (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) f)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

/-- Direct image along separated finite type morphisms over a finite type scheme
preserves bounded constructibility. For immersions it preserves the middle lower
bound, with invertible adjunction counit in the closed and open cases. -/
def SeparatedDirectImageStatement : Prop :=
  ∀ (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
  ∀ (X Y : Scheme.{u}) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f],
    ∃ h : PushStable ℓ f,
      (IsImmersion f → ∀ (K : Db ℓ Y) (n : ℤ), ge ℓ Y n K → ge ℓ X n ((push ℓ f h).obj K)) ∧
      (IsOpenImmersion f ∨ IsClosedImmersion f → IsIso (pullPush ℓ f h).counit)

end Langlands.Geometry.Perverse
