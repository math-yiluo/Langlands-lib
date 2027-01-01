import Langlands.Endoscopy.GeometricTransfer.ArchOrbitSlice
import Langlands.Endoscopy.GeometricTransfer.ArchOrbitEquations
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Conjugacy in self-adjoint algebraic matrix groups -/

noncomputable section
open Set Matrix Langlands.LinearLieGroup Langlands.GroupScheme.GeneralLinear
open Langlands.Group.AlgebraicMatrixPowers
open scoped Matrix.Norms.Operator ComplexOrder ComplexConjugate
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.LieProjection

variable {F : Type*} [RCLike F] {n : Type} [Fintype n] [DecidableEq n]

/-- The real Hilbert–Schmidt form. -/
def form (n F : Type*) [Fintype n] [RCLike F] :
    LinearMap.BilinForm ℝ (Matrix n n F) :=
  LinearMap.mk₂ ℝ (fun X Y => RCLike.re (trace (Xᴴ * Y)))
    (by intros; simp [add_mul])
    (by intros; simp [smul_mul_assoc, RCLike.smul_re])
    (by intros; simp [mul_add])
    (by intros; simp [mul_smul_comm, RCLike.smul_re])

omit [DecidableEq n] in
theorem form_symm (X Y : Matrix n n F) : form n F X Y = form n F Y X := by
  change RCLike.re (trace (Xᴴ * Y)) = RCLike.re (trace (Yᴴ * X))
  rw [← RCLike.conj_re, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq n] in
theorem form_definite (X : Matrix n n F) (h : form n F X X = 0) : X = 0 := by
  change RCLike.re (trace (Xᴴ * X)) = 0 at h
  have hs : conj (trace (Xᴴ * X)) = trace (Xᴴ * X) := by
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [← RCLike.conj_eq_iff_re.mp hs, h, RCLike.ofReal_zero]

omit [DecidableEq n] in
theorem form_compl (L : Submodule ℝ (Matrix n n F)) :
    IsCompl L ((form n F).orthogonal L) := by
  have hr : (form n F).IsRefl := fun x y h => (form_symm x y) ▸ h
  rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr, Submodule.disjoint_def]
  intro x hx hx'
  exact form_definite x (hx' x hx)

theorem form_conj (a : GL n F) (X Y : Matrix n n F) :
    form n F X (a.val * Y * (a⁻¹).val) =
      form n F ((star a).val * X * ((star a)⁻¹).val) Y := by
  change RCLike.re (trace (Xᴴ * (a.val * Y * (a⁻¹).val))) =
    RCLike.re (trace ((a.valᴴ * X * (a⁻¹).valᴴ)ᴴ * Y))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, trace_mul_cycle']
  simp only [mul_assoc]

variable (H : Subgroup (GL n F)) (hH : IsClosed (H : Set (GL n F)))
    (hstar : ∀ a ∈ H, star a ∈ H)

/-- Projection onto the real Lie algebra using the real Hilbert–Schmidt form. -/
def orthogonal (hstar : ∀ a ∈ H, star a ∈ H) :
    LieProjection H (lieSubmodule H hH) where
  proj := ((lieSubmodule H hH).projection _ (form_compl _)).toContinuousLinearMap
  mem := Submodule.projection_apply_mem (form_compl _)
  fix := fun _ hx => Submodule.projection_apply_of_mem_left (form_compl _) hx
  invariant := by
    intro a ha v hv
    have hv' := (Submodule.projection_apply_eq_zero_iff (form_compl (lieSubmodule H hH))
      (x := v)).mp hv
    apply (Submodule.projection_apply_eq_zero_iff (form_compl (lieSubmodule H hH))).mpr
    intro x hx
    rw [form_conj]
    exact hv' _ (conj_mem_lieSubmodule hH (hstar a ha) hx)

theorem closed (hpoly : IsPolynomiallyDefined H) : IsClosed (H : Set (GL n F)) := by
  obtain ⟨S, hS⟩ := hpoly
  have hv : Continuous (fun g : GL n F => values g) := by
    refine continuous_pi fun k => ?_
    cases k with
    | entry i j => exact Units.continuous_val.matrix_elem i j
    | inverseEntry i j => exact Units.continuous_coe_inv.matrix_elem i j
  have he : (H : Set (GL n F)) = ⋂ p ∈ S, {g | MvPolynomial.eval (values g) p = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact hS g
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((MvPolynomial.continuous_eval p).comp hv) continuous_const

include hstar in
theorem finite_conjugacy (hpoly : IsPolynomiallyDefined H) (s : GL n F) :
    ∃ B ⊆ (H : Set (GL n F)), B.Finite ∧
      ∀ x ∈ H, (∃ g : GL n F, g * s * g⁻¹ = x) →
        ∃ y ∈ B, ∃ v ∈ H, v * y * v⁻¹ = x := by
  have hc := closed H hpoly
  exact PreconnectedCover.finite_conjugacy H hpoly
    ((orthogonal H hc hstar).local_conj (isExpLieAlgebra_of_isClosed H hc)) s

end Langlands.Endoscopy.GeometricTransfer.LieProjection
