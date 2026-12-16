import Langlands.GroupScheme.SchemeAction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.DualNumber

/-! # The relative Lie functor and Zariski localization -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

/-- The dual numbers over the integers, lifted to the universe of the test schemes. -/
abbrev dualSpec : Scheme.{u} := Spec (CommRingCat.of (DualNumber (ULift.{u} ℤ)))

variable {S : Scheme.{u}}

/-- The scheme `T[ε]` over the same base as `T`. -/
def infinitesimal (T : Over S) : Over S :=
  Over.mk ((prod.fst : T.left ⨯ dualSpec ⟶ T.left) ≫ T.hom)

/-- Projection of the split thickening. -/
def infinitesimalProj (T : Over S) : infinitesimal T ⟶ T :=
  Over.homMk prod.fst rfl

/-- The zero section, obtained by setting ε equal to zero. -/
def infinitesimalZero (T : Over S) : T ⟶ infinitesimal T :=
  Over.homMk (prod.lift (𝟙 T.left) (specULiftZIsTerminal.from T.left ≫
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (ULift.{u} ℤ)
      (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom))) (by simp [infinitesimal])

/-- A change of test scheme acts identically on the infinitesimal parameter. -/
def infinitesimalMap {T U : Over S} (f : T ⟶ U) : infinitesimal T ⟶ infinitesimal U :=
  Over.homMk (prod.map f.left (𝟙 dualSpec)) (by simp [infinitesimal])

/-- The identity kernel on an arbitrary scheme test. -/
abbrev relativeKernel (G : GroupScheme S) (T : Over S) :=
  { x : infinitesimal T ⟶ G.X // infinitesimalZero T ≫ x = 1 }

/-- An affine representative of the relative Lie functor, with its left adjoint action. -/
structure RelativeVector (G : GroupScheme S) where
  X : Over S
  affine : IsAffineHom X.hom
  points : ∀ T : Over S, (T ⟶ X) ≃ relativeKernel G T
  naturality : ∀ {T U : Over S} (f : T ⟶ U) (x : U ⟶ X),
    (points T (f ≫ x)).val = infinitesimalMap f ≫ (points U x).val
  adjointAction : SchemeAction G X
  adjoint_spec : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ X),
    (points T (adjointAction.act g x)).val =
      (infinitesimalProj T ≫ g) * (points T x).val * (infinitesimalProj T ≫ g)⁻¹

/-- Representability of the Lie functor with the adjoint action is local on the base. -/
def RelativeVectorGluingStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) (𝒰 : S.OpenCover.{u}),
    (∀ i : 𝒰.I₀, Nonempty (RelativeVector ((GroupScheme.baseChange (𝒰.f i)).obj G))) →
    Nonempty (RelativeVector G)

end Langlands.GroupScheme.Lie
