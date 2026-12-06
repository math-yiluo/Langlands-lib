import Langlands.Algebra.TensorProductCenter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Centers and corresponding generators under scalar extension -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

variable {F E A B : Type*} [Field F] [Field E] [Algebra F E]
  [Ring A] [Algebra F A] [Ring B] [Algebra F B]

variable (E A) in
/-- Extending scalars commutes with taking the associative center. -/
def scalarExtensionCenter :
    E ⊗[F] Subalgebra.center F A ≃ₐ[E] Subalgebra.center E (E ⊗[F] A) := by
  let j : E ≃ₐ[F] Subalgebra.center F E :=
    Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (Subalgebra.center_eq_top F E).symm)
  let e := (Algebra.TensorProduct.congr j (AlgEquiv.refl :
    Subalgebra.center F A ≃ₐ[F] Subalgebra.center F A)).trans (tensorProductCenter F E A)
  have h : Subalgebra.center F (E ⊗[F] A) =
      (Subalgebra.center E (E ⊗[F] A)).restrictScalars F := by
    ext z
    rfl
  exact {
    toRingEquiv := (e.trans (Subalgebra.equivOfEq _ _ h)).toRingEquiv
    commutes' := fun t => Subtype.ext (rfl : _ = t ⊗ₜ[F] (1 : A)) }

@[simp] theorem scalarExtensionCenter_tmul (t : E) (z : Subalgebra.center F A) :
    (scalarExtensionCenter E A (t ⊗ₜ[F] z)).val = t ⊗ₜ[F] z.val := rfl

/-- An isomorphism after scalar extension identifies the dimensions of the
two centers over the ground field. -/
theorem finrank_center_eq_of_scalarExtension
    (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] B) :
    Module.finrank F (Subalgebra.center F A) = Module.finrank F (Subalgebra.center F B) := by
  let eZ := (scalarExtensionCenter E A).trans
    ((LieEnvelopingEquiv.center e).trans (scalarExtensionCenter E B).symm)
  simpa only [Module.finrank_baseChange] using eZ.toLinearEquiv.finrank_eq

variable (E A) in
private def extendedInclusion : A →ₐ[F] E ⊗[F] A :=
  Algebra.TensorProduct.includeRight

private theorem extendedInclusion_injective :
    Function.Injective (extendedInclusion (F := F) E A) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap F E).injective

/-- Corresponding elements under an isomorphism after scalar extension
generate isomorphic ground-field algebras. -/
def adjoinEquiv_of_scalarExtension (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] B)
    {a : A} {b : B} (h : e (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] b) :
    Algebra.adjoin F ({a} : Set A) ≃ₐ[F] Algebra.adjoin F ({b} : Set B) := by
  let f := (e.restrictScalars F).toAlgHom.comp (extendedInclusion (F := F) E A)
  let g := extendedInclusion (F := F) E B
  have hf : Function.Injective f := e.injective.comp extendedInclusion_injective
  have hg : Function.Injective g := extendedInclusion_injective
  have heq : (Algebra.adjoin F ({a} : Set A)).map f = (Algebra.adjoin F ({b} : Set B)).map g := by
    rw [← Algebra.adjoin_image, ← Algebra.adjoin_image, Set.image_singleton, Set.image_singleton]
    exact congrArg (fun z => Algebra.adjoin F ({z} : Set (E ⊗[F] B))) h
  exact ((Subalgebra.equivMapOfInjective _ f hf).trans (Subalgebra.equivOfEq _ _ heq)).trans
    (Subalgebra.equivMapOfInjective _ g hg).symm

/-- The equivalence of generated algebras agrees pointwise with the
given scalar-extension isomorphism. -/
theorem adjoinEquiv_of_scalarExtension_tmul (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] B)
    {a : A} {b : B} (h : e (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] b)
    (x : Algebra.adjoin F ({a} : Set A)) :
    1 ⊗ₜ[F] (adjoinEquiv_of_scalarExtension e h x).val = e (1 ⊗ₜ[F] x.val) := by
  let g := extendedInclusion (F := F) E B
  have hg : Function.Injective g := extendedInclusion_injective
  change g (adjoinEquiv_of_scalarExtension e h x).val = _
  rw [← Subalgebra.coe_equivMapOfInjective_apply _ g hg]
  simp only [g, adjoinEquiv_of_scalarExtension, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- If the corresponding element generates the center of `B`, then `a` generates the
center of `A`, provided `A` is finite-dimensional over `F`. -/
theorem center_eq_adjoin_of_scalarExtension [FiniteDimensional F A]
    (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] B) {a : A} {b : B} (h : e (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] b)
    (hb : Subalgebra.center F B = Algebra.adjoin F ({b} : Set B)) :
    Subalgebra.center F A = Algebra.adjoin F ({a} : Set A) := by
  have hb' : b ∈ Subalgebra.center F B := hb ▸ Algebra.subset_adjoin (Set.mem_singleton b)
  have hcentral : (1 ⊗ₜ[F] b) ∈ Subalgebra.center E (E ⊗[F] B) :=
    (scalarExtensionCenter E B (1 ⊗ₜ[F] (⟨b, hb'⟩ : Subalgebra.center F B))).property
  have ha : a ∈ Subalgebra.center F A := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    let f := extendedInclusion (F := F) E A
    have hf : Function.Injective f := extendedInclusion_injective
    apply hf
    apply e.injective
    simp only [map_mul]
    change e (1 ⊗ₜ[F] x) * e (1 ⊗ₜ[F] a) = e (1 ⊗ₜ[F] a) * e (1 ⊗ₜ[F] x)
    rw [h]
    exact Subalgebra.mem_center_iff.mp hcentral (e (1 ⊗ₜ[F] x))
  have hle : Algebra.adjoin F ({a} : Set A) ≤ Subalgebra.center F A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ha)
  have hrank := (adjoinEquiv_of_scalarExtension e h).toLinearEquiv.finrank_eq
  rw [← hb, ← finrank_center_eq_of_scalarExtension e] at hrank
  exact (Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle hrank.ge)).symm

end Langlands.Algebra
