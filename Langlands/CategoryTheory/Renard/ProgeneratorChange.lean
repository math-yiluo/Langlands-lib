import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

noncomputable section

open CategoryTheory

namespace Langlands.Renard.ProgeneratorTransport

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] {source target : C}

def endRingEquivOfIso (comparison : source ≅ target) : End source ≃+* End target where
  __ := comparison.conj
  map_add' first second := by
    apply End.ext
    change (comparison.conj (first + second)).asHom =
      (comparison.conj first + comparison.conj second).asHom
    simp only [Iso.conj_apply_asHom, End.add_asHom, Preadditive.comp_add, Preadditive.add_comp]

private def precompLinearEquiv (comparison : source ≅ target) (object : C) :
    (ModuleCat.restrictScalars (endRingEquivOfIso comparison).op.toRingHom).obj
      ((preadditiveCoyonedaObj target).obj object) ≃ₗ[(End source)ᵐᵒᵖ]
        (preadditiveCoyonedaObj source).obj object where
  toFun morphism := comparison.hom ≫ morphism
  invFun morphism := comparison.inv ≫ morphism
  left_inv morphism := comparison.inv_hom_id_assoc morphism
  right_inv morphism := comparison.hom_inv_id_assoc morphism
  map_add' first second := Preadditive.comp_add _ _ _ _ _ _
  map_smul' scalar morphism := by
    let underlying : target ⟶ object := morphism
    change comparison.hom ≫ (comparison.conj scalar.unop).asHom ≫ underlying =
      scalar.unop.asHom ≫ comparison.hom ≫ underlying
    simp only [Iso.conj_apply_asHom, Category.assoc, Iso.hom_inv_id_assoc]

def coyonedaChangeIso (comparison : source ≅ target) :
    preadditiveCoyonedaObj target ⋙
        ModuleCat.restrictScalars (endRingEquivOfIso comparison).op.toRingHom ≅
      preadditiveCoyonedaObj source :=
  NatIso.ofComponents (fun object => (precompLinearEquiv comparison object).toModuleIso)
    (fun morphism => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro input
      exact (Category.assoc comparison.hom input morphism).symm)

theorem isEquivalence_coyoneda_of_iso (comparison : source ≅ target)
    [(preadditiveCoyonedaObj source).IsEquivalence] :
    (preadditiveCoyonedaObj target).IsEquivalence := by
  let scalarChange := (endRingEquivOfIso comparison.symm).op
  let := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv.{v} scalarChange
  exact Functor.isEquivalence_of_iso (coyonedaChangeIso comparison.symm)

end Langlands.Renard.ProgeneratorTransport
