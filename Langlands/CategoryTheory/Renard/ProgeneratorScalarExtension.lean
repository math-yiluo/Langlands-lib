import Langlands.Algebra.UnitalScalarExtensionAdjunctionProofs
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

noncomputable section

open CategoryTheory

namespace Langlands.Renard.ProgeneratorTransport

universe uC uD w

variable {C : Type uC} [Category.{w} C] [Preadditive C]
  {D : Type uD} [Category.{w} D] [Preadditive D]

def inducedEndRingHom (induce : C ⥤ D) [induce.Additive] (generator : C) :
    End generator →+* End (induce.obj generator) where
  __ := induce.mapEnd generator
  map_add' _ _ := by
    apply End.ext
    exact induce.map_add
  map_zero' := by
    apply End.ext
    exact induce.map_zero generator generator

theorem inducedEndRingHom_injective (induce : C ⥤ D) [induce.Additive] [induce.Faithful]
    (generator : C) : Function.Injective (inducedEndRingHom induce generator) := by
  intro first second equality
  have hm := congrArg End.asHom equality
  change induce.map first.asHom = induce.map second.asHom at hm
  exact End.ext (induce.map_injective hm)

variable {induce : C ⥤ D} {restrict : D ⥤ C} [induce.Additive]

open Langlands.Algebra.UnitalScalarExtension

private def homLinearEquiv (adjunction : induce ⊣ restrict) (generator : C) (target : D) :
    (restriction (inducedEndRingHom induce generator).op).obj
        ((preadditiveCoyonedaObj (induce.obj generator)).obj target) ≃ₗ[(End generator)ᵐᵒᵖ]
      (preadditiveCoyonedaObj generator).obj (restrict.obj target) where
  __ := adjunction.homAddEquiv generator target
  map_smul' scalar morphism := by
    change adjunction.homEquiv generator target (induce.map scalar.unop.asHom ≫ morphism) =
      scalar.unop.asHom ≫ adjunction.homEquiv generator target morphism
    exact adjunction.homEquiv_naturality_left scalar.unop.asHom morphism

def restrictEndModuleIso (adjunction : induce ⊣ restrict) (generator : C) :
    preadditiveCoyonedaObj (induce.obj generator) ⋙
        restriction (inducedEndRingHom induce generator).op ≅
      restrict ⋙ preadditiveCoyonedaObj generator :=
  NatIso.ofComponents (fun target => (homLinearEquiv adjunction generator target).toModuleIso)
    (fun {source target} morphism => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro input
      exact adjunction.homEquiv_naturality_right input morphism)

def induceEndModuleIso (adjunction : induce ⊣ restrict) (generator : C)
    [(preadditiveCoyonedaObj generator).IsEquivalence]
    [(preadditiveCoyonedaObj (induce.obj generator)).IsEquivalence] :
    (preadditiveCoyonedaObj generator).asEquivalence.inverse ⋙ induce ⋙
        preadditiveCoyonedaObj (induce.obj generator) ≅
      functor.{w, w, w} (inducedEndRingHom induce generator).op := by
  let sourceEquivalence := (preadditiveCoyonedaObj generator).asEquivalence
  let targetEquivalence := (preadditiveCoyonedaObj (induce.obj generator)).asEquivalence
  let restrictScalars := restriction.{w, w, w} (inducedEndRingHom induce generator).op
  let rightIso : targetEquivalence.inverse ⋙ restrict ⋙ sourceEquivalence.functor ≅
      restrictScalars :=
    (Functor.isoWhiskerLeft targetEquivalence.inverse
      (restrictEndModuleIso adjunction generator).symm).trans
      ((Functor.associator _ _ _).symm.trans
        ((Functor.isoWhiskerRight targetEquivalence.counitIso restrictScalars).trans
          (Functor.leftUnitor restrictScalars)))
  exact ((sourceEquivalence.symm.toAdjunction.comp (adjunction.comp
    targetEquivalence.toAdjunction)).ofNatIsoRight rightIso).leftAdjointUniq
      (Langlands.Algebra.UnitalScalarExtensionAdjunction.adjunction
        (inducedEndRingHom induce generator).op)

end Langlands.Renard.ProgeneratorTransport
