import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # The norm image of a group lattice and invariant forms -/

noncomputable section
universe u v w
open scoped TensorProduct

namespace Langlands.Representation

variable {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
  (τ : W →* (X ≃ₗ[ℤ] X)) (H : Subgroup W) [Finite H]

/-- The additive representation restricted to `H`. -/
def restrictedLattice : _root_.Representation ℤ H X where
  toFun h := (τ h).toLinearMap
  map_one' := by change (τ 1).toLinearMap = _; rw [map_one]; rfl
  map_mul' g h := by change (τ (g.val * h.val)).toLinearMap = _; rw [map_mul]; rfl

/-- Sum over the subgroup, with a locally chosen enumeration. -/
def latticeNorm : X →ₗ[ℤ] X :=
  letI := Fintype.ofFinite H
  (restrictedLattice τ H).norm

theorem latticeNorm_apply [Fintype H] (x : X) :
    latticeNorm τ H x = ∑ h : H, τ h x := by
  unfold latticeNorm
  rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]
  simp [Representation.norm, restrictedLattice]

theorem latticeNorm_invariant (w : W) (hw : w ∈ H) (x : X) :
    latticeNorm τ H (τ w x) = latticeNorm τ H x := by
  let _ := Fintype.ofFinite H
  exact (restrictedLattice τ H).norm_self_apply ⟨w, hw⟩ x

/-- The image of the norm, a quotient of the original lattice. -/
abbrev normLattice := LinearMap.range (latticeNorm τ H)

/-- The quotient map to the norm image. -/
abbrev normProjection : X →ₗ[ℤ] normLattice τ H :=
  (latticeNorm τ H).rangeRestrict

theorem normProjection_surjective : Function.Surjective (normProjection τ H) :=
  LinearMap.surjective_rangeRestrict _

theorem normProjection_invariant (w : W) (hw : w ∈ H) (x : X) :
    normProjection τ H (τ w x) = normProjection τ H x :=
  Subtype.ext (latticeNorm_invariant τ H w hw x)

variable (K : Type w) [Field K]

/-- Additive `K`-valued forms on the lattice invariant under `H`. -/
def invariantForms : Submodule K (X →ₗ[ℤ] K) where
  carrier := {f | ∀ w ∈ H, ∀ x, f (τ w x) = f x}
  add_mem' hf hg w hw x := by rw [LinearMap.add_apply, LinearMap.add_apply, hf w hw, hg w hw]
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hf w hw x := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hf w hw]

/-- Pull a form back to `X` along the norm projection. -/
def pullNormForm : (normLattice τ H →ₗ[ℤ] K) →ₗ[K] invariantForms τ H K where
  toFun f := ⟨f.comp (normProjection τ H), fun w hw x =>
    congrArg f (normProjection_invariant τ H w hw x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When the order of `H` is invertible all invariant forms arise uniquely
from the norm image. -/
def normFormsEquiv (hH : (Nat.card H : K) ≠ 0) :
    (normLattice τ H →ₗ[ℤ] K) ≃ₗ[K] invariantForms τ H K :=
  LinearEquiv.ofBijective (pullNormForm τ H K) (by
    constructor
    · intro f g h
      ext y
      obtain ⟨x, rfl⟩ := normProjection_surjective τ H y
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · intro f
      refine ⟨(Nat.card H : K)⁻¹ • f.val.comp (normLattice τ H).subtype, ?_⟩
      apply Subtype.ext
      ext x
      change (Nat.card H : K)⁻¹ * f.val (latticeNorm τ H x) = f.val x
      let _ := Fintype.ofFinite H
      rw [latticeNorm_apply, map_sum]
      have hsum : ∀ w : H, f.val (τ w x) = f.val x := fun w => f.property w w.property x
      simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      exact inv_mul_cancel_left₀ hH _)

theorem finrank_invariantForms [Module.Free ℤ X] [Module.Finite ℤ X]
    (hH : (Nat.card H : K) ≠ 0) :
    Module.finrank K (invariantForms τ H K) = Module.finrank ℤ (normLattice τ H) := by
  let e : invariantForms τ H K ≃ₗ[K] Module.Dual K (K ⊗[ℤ] normLattice τ H) :=
    (normFormsEquiv τ H K hH).symm.trans (LinearMap.liftBaseChangeEquiv K)
  rw [e.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_baseChange]

end Langlands.Representation
