import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! Splitting into fixed and transverse directions for a form-preserving action. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.LinearAlgebra

open LinearMap

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- The fixed space of a form-preserving linear equivalence has the range of `e - 1`
as a complement when the form on the fixed space is nondegenerate. -/
def FixedSpaceBilinearSplittingStatement [FiniteDimensional K V]
    (e : V ≃ₗ[K] V) (B : LinearMap.BilinForm K V) : Prop :=
  let D := e.toLinearMap - LinearMap.id
  (∀ x y, B (e x) (e y) = B x y) → (B.restrict (ker D)).Nondegenerate →
    IsCompl (range D) (ker D)

theorem fixedSpaceBilinearSplitting [FiniteDimensional K V]
    (e : V ≃ₗ[K] V) (B : LinearMap.BilinForm K V) :
    FixedSpaceBilinearSplittingStatement e B := by
  intro hB hK
  let D := e.toLinearMap - LinearMap.id
  change IsCompl (range D) (ker D)
  apply (Submodule.isCompl_iff_disjoint _ _ D.finrank_range_add_finrank_ker.ge).mpr
  refine Submodule.disjoint_def.mpr ?_
  intro x hr hk
  suffices hx : (⟨x, hk⟩ : ker D) = 0 from congrArg Subtype.val hx
  apply hK.1
  intro y
  obtain ⟨z, rfl⟩ := hr
  have hy : e (y : V) = y := sub_eq_zero.mp y.property
  change B (e z - z) (y : V) = 0
  rw [map_sub, LinearMap.sub_apply, ← hy, hB, hy, sub_self]

/-- If the range and the kernel of `D` are complementary, applying `D` to the
first component of their direct sum and adding the second gives a linear equivalence. -/
def rangeKerSliceEquiv [FiniteDimensional K V] (D : V →ₗ[K] V)
    (hD : IsCompl (range D) (ker D)) : (range D × ker D) ≃ₗ[K] V := by
  let f : range D →ₗ[K] range D := D.rangeRestrict.comp (range D).subtype
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : (x : V) - (y : V) ∈ ker D := by
      change D ((x : V) - (y : V)) = 0
      rw [map_sub, show D (x : V) = D (y : V) from congrArg Subtype.val he, sub_self]
    exact Submodule.disjoint_def.mp hD.disjoint _ (x - y).property hk
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact (e.prodCongr (LinearEquiv.refl K (ker D))).trans (Submodule.prodEquivOfIsCompl _ _ hD)

@[simp] theorem rangeKerSliceEquiv_apply [FiniteDimensional K V] (D : V →ₗ[K] V)
    (hD : IsCompl (range D) (ker D)) (z : range D × ker D) :
    rangeKerSliceEquiv D hD z = D (z.1 : V) + (z.2 : V) := rfl

end Langlands.LinearAlgebra
