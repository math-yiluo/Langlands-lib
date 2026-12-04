import Langlands.AbelianScheme.ComplexPeriodTorsion
import Langlands.AbelianScheme.LieAdditivityProof

/-! # The additive complex coordinate differential -/

noncomputable section

open CategoryTheory

namespace Langlands.AbelianScheme.ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {A B C : AbelianScheme ComplexBase}

@[simp] theorem coordinateDifferential_zero : u.coordinateDifferential (0 : A ⟶ B) = 0 := by
  have he : (complexLieFunctor.map (0 : A ⟶ B)).hom = 0 := by
    change (_root_.AlgebraicGeometry.moduleSpecΓFunctor.map ((lieFunctor ComplexBase).map
      (0 : A ⟶ B))).hom = 0
    rw [Functor.map_zero (lieFunctor ComplexBase)]
    rfl
  simp only [coordinateDifferential, he, LinearMap.zero_comp, LinearMap.comp_zero]

@[simp] theorem coordinateDifferential_add (f g : A ⟶ B) :
    u.coordinateDifferential (f + g) = u.coordinateDifferential f + u.coordinateDifferential g := by
  have he : (complexLieFunctor.map (f + g)).hom =
      (complexLieFunctor.map f).hom + (complexLieFunctor.map g).hom := by
    change (_root_.AlgebraicGeometry.moduleSpecΓFunctor.map ((lieFunctor ComplexBase).map (f + g))).hom = _
    rw [Functor.map_add (lieFunctor ComplexBase)]
    rfl
  simp only [coordinateDifferential, he, LinearMap.add_comp, LinearMap.comp_add]

@[simp] theorem coordinateDifferential_id :
    u.coordinateDifferential (𝟙 A) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [coordinateDifferential, complexLieFunctor.map_id, ModuleCat.hom_id,
    LinearMap.id_comp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply]

theorem coordinateDifferential_comp (f : A ⟶ B) (g : B ⟶ C) :
    u.coordinateDifferential (f ≫ g) = (u.coordinateDifferential g).comp (u.coordinateDifferential f) := by
  apply LinearMap.ext
  intro v
  simp only [coordinateDifferential, complexLieFunctor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end Langlands.AbelianScheme.ComplexExponentialSystem
