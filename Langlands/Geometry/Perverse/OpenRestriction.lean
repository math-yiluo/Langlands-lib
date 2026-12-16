import Langlands.Geometry.Perverse.ImmersionSupport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Extension by zero and middle bounds for an open immersion -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Levelwise extension by zero preserves bounded constructibility. -/
def OpenExtensionStable (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : Prop :=
  ∀ K : Db ℓ U, ProEtale.boundedConstructible (coeff ℓ X)
    (D((j)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj)

/-- Extension by zero along an open immersion on bounded constructible complexes. -/
def extendByZero (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (h : OpenExtensionStable ℓ j) : Db ℓ U ⥤ Db ℓ X :=
  (ProEtale.boundedConstructible _).lift
    ((ProEtale.boundedConstructible _).ι ⋙ D((j)_!open⟦Profinite.padicAlgClRingObj ℓ⟧)) h

/-- Extension by zero is left adjoint to restriction. -/
def extendPull (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (h : OpenExtensionStable ℓ j) : extendByZero ℓ j h ⊣ pull ℓ j :=
  let Λ := Profinite.padicAlgClRingObj ℓ
  Adjunction.restrictFullyFaithful
    ((derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j).ofNatIsoRight
      (leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j).symm)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

/-- Extension by zero is fully faithful and preserves middle upper bounds.
Open restriction preserves both middle bounds. -/
def OpenRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (X U : Scheme.{u})
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j],
    ∃ h : OpenExtensionStable ℓ j, IsIso (extendPull ℓ j h).unit ∧
      (∀ (K : Db ℓ U) (n : ℤ), le ℓ U n K → le ℓ X n ((extendByZero ℓ j h).obj K)) ∧
      ∀ (K : Db ℓ X) (n : ℤ),
        (le ℓ X n K → le ℓ U n ((pull ℓ j).obj K)) ∧
        (ge ℓ X n K → ge ℓ U n ((pull ℓ j).obj K))

end Langlands.Geometry.Perverse
