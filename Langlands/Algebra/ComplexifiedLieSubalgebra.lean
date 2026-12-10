import Langlands.Algebra.ComplexifiedCartan
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Flat.Basic

/-! # Complexifications of real Cartan subalgebras -/

open LieAlgebra TensorProduct
open scoped TensorProduct

noncomputable section

namespace Langlands.Algebra

open LieCentralRadical

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The complexification of a real Lie subalgebra, realized as a subalgebra
of the complexified ambient Lie algebra. -/
abbrev complexifiedLieSubalgebra (H : LieSubalgebra ℝ L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  H.complexification

/-- Complexifying the inclusion of a Lie subalgebra identifies its scalar
extension with its range. -/
def complexifiedLieSubalgebraEquiv (H : LieSubalgebra ℝ L) :
    ℂ ⊗[ℝ] H ≃ₗ⁅ℂ⁆ complexifiedLieSubalgebra H :=
  LieEquiv.ofInjective (baseChangeHom (K := ℂ) H.incl)
    (Module.Flat.lTensor_preserves_injective_linearMap H.toSubmodule.subtype Subtype.val_injective)

@[simp]
theorem complexifiedLieSubalgebraEquiv_apply (H : LieSubalgebra ℝ L) (x : ℂ ⊗[ℝ] H) :
    complexifiedLieSubalgebraEquiv H x = (baseChangeHom (K := ℂ) H.incl).rangeRestrict x :=
  rfl

private def component (f : ℂ →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] L →ₗ[ℝ] L :=
  (TensorProduct.lid ℝ L).toLinearMap.comp (TensorProduct.map f LinearMap.id)

private theorem component_tmul (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (x : L) :
    component f (z ⊗ₜ[ℝ] x) = f z • x := by
  simp [component]

private theorem component_mem (f : ℂ →ₗ[ℝ] ℝ) (H : LieSubalgebra ℝ L)
    {x : ℂ ⊗[ℝ] L} (hx : x ∈ complexifiedLieSubalgebra H) :
    component f x ∈ H := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul z h =>
    change component f (z ⊗ₜ[ℝ] (h : L)) ∈ H
    rw [component_tmul]
    exact H.smul_mem (f z) h.property
  | add y z hy hz => simpa only [map_add] using H.add_mem hy hz

private theorem component_lie_real (f : ℂ →ₗ[ℝ] ℝ) (x : ℂ ⊗[ℝ] L) (h : L) :
    component f ⁅x, (1 : ℂ) ⊗ₜ[ℝ] h⁆ = ⁅component f x, h⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    simp only [ExtendScalars.bracket_tmul, mul_one, component_tmul, smul_lie]
  | add x y hx hy => simp only [add_lie, map_add, hx, hy]

private theorem eq_tmul_components (x : ℂ ⊗[ℝ] L) :
    x = (1 : ℂ) ⊗ₜ[ℝ] component Complex.reLm x +
      Complex.I ⊗ₜ[ℝ] component Complex.imLm x := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    rw [component_tmul, component_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    change z ⊗ₜ[ℝ] x = ((z.re : ℂ) * 1) ⊗ₜ[ℝ] x + ((z.im : ℂ) * Complex.I) ⊗ₜ[ℝ] x
    rw [← TensorProduct.add_tmul, mul_one, Complex.re_add_im]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, add_add_add_comm, ← hx, ← hy]

/-- A real Cartan remains a Cartan upon complexification. -/
theorem isCartanSubalgebra_complexified (H : LieSubalgebra ℝ L) (hH : H.IsCartanSubalgebra) :
    (complexifiedLieSubalgebra H).IsCartanSubalgebra := by
  let C := complexifiedLieSubalgebra H
  refine ⟨?_, le_antisymm ?_ C.le_normalizer⟩
  · let : LieRing.IsNilpotent H := hH.nilpotent
    let e := complexifiedLieSubalgebraEquiv H
    exact (Equiv.lieModule_isNilpotent_iff e e.toLinearEquiv
      fun x y => (e.map_lie x y).symm).mp inferInstance
  · intro x hx
    have hpart (f : ℂ →ₗ[ℝ] ℝ) : component f x ∈ H := by
      rw [← hH.self_normalizing]
      apply (H.mem_normalizer_iff _).mpr
      intro h hh
      rw [← component_lie_real]
      exact component_mem f H ((C.mem_normalizer_iff x).mp hx _ ⟨1 ⊗ₜ[ℝ] (⟨h, hh⟩ : H), rfl⟩)
    rw [eq_tmul_components x]
    exact C.add_mem ⟨1 ⊗ₜ[ℝ] (⟨_, hpart Complex.reLm⟩ : H), rfl⟩
      ⟨Complex.I ⊗ₜ[ℝ] (⟨_, hpart Complex.imLm⟩ : H), rfl⟩

end Langlands.Algebra
