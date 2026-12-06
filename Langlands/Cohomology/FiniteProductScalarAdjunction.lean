import Langlands.Cohomology.AdditiveAdjunction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Scalar adjunction in finite product coordinates -/

noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace Langlands.Cohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars.{u, u, u} φ
set_option hygiene false in
local notation "Res" => ModuleCat.restrictScalars.{u} φ
set_option hygiene false in
local notation "adj" => ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ

/-- In finite product coordinates, if every component becomes invertible under the
scalar adjunction, so does the original morphism. -/
theorem isIso_scalarAdjunct_of_finiteProduct {I : Type u} [Finite I]
    {A : ModuleCat.{u} R} {B : ModuleCat.{u} S}
    {M : I → ModuleCat.{u} R} {N : I → ModuleCat.{u} S}
    (f : A ⟶ (Res).obj B) (eA : A ≃ₗ[R] (∀ j, M j)) (eB : B ≃ₗ[S] (∀ j, N j))
    (g : ∀ j, M j ⟶ (Res).obj (N j))
    (h : ∀ a j, eB (f a) j = g j (eA a j))
    (hg : ∀ j, IsIso (((adj).homEquiv _ _).symm (g j))) :
    IsIso (((adj).homEquiv _ _).symm f) := by
  classical
  let : Algebra R S := φ.toAlgebra
  let := Fintype.ofFinite I
  let t (j : I) := ((adj).homEquiv _ _).symm (g j)
  have (j : I) : IsIso (t j) := hg j
  let c : (Ext).obj A ≃ₗ[S] (∀ j, (Ext).obj (M j)) :=
    (LinearEquiv.baseChange R S A (∀ j, M j) eA).trans
      (TensorProduct.piRight R S S (fun j => M j))
  let e := c.trans ((LinearEquiv.piCongrRight fun j => (asIso (t j)).toLinearEquiv).trans eB.symm)
  convert (inferInstance : IsIso e.toModuleIso.hom) using 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  apply eB.injective
  funext j
  let z : (Ext).obj A := (1 : S) ⊗ₜ[R,φ] a
  change eB (((adj).homEquiv _ _).symm f z) j = eB (e z) j
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_apply]
  change eB (((adj).homEquiv _ _).symm f ((1 : S) ⊗ₜ[R,φ] a)) j =
    t j ((1 : S) ⊗ₜ[R,φ] eA a j)
  have hf := ConcreteCategory.congr_hom (((adj).homEquiv _ _).apply_symm_apply f) a
  have ht := ConcreteCategory.congr_hom (((adj).homEquiv _ _).apply_symm_apply (g j)) (eA a j)
  change ((adj).homEquiv _ _).symm f ((1 : S) ⊗ₜ[R,φ] a) = f a at hf
  change t j ((1 : S) ⊗ₜ[R,φ] eA a j) = g j (eA a j) at ht
  rw [hf, ht]
  exact h a j

end Langlands.Cohomology
