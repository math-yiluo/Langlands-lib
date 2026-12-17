import Langlands.Ngo.ToralGenerators
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The graded Weyl action on polynomial functions -/

set_option autoImplicit false
noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace Langlands.Ngo

variable {k ι X Y σ τ : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]

def toralLinearMap (k : Type*) [Field k] (X : Type*) [AddCommGroup X] : X →ₗ[ℤ] toralAlgebra k X :=
  ((SymmetricAlgebra.ι k _).restrictScalars ℤ).comp (TensorProduct.mk ℤ k X 1)

lemma toralLinearMap_apply (x : X) : toralLinearMap k X x = toralLinear k x := rfl

lemma toralLinear_homogeneous (B : Module.Basis σ ℤ X) (x : X) :
    IsHomogeneous (toralCoordinates k B (toralLinear k x)) 1 := by
  have hx : x ∈ Submodule.span ℤ (Set.range B) := by rw [B.span_eq]; exact Submodule.mem_top
  change toralCoordinates k B (toralLinearMap k X x) ∈ homogeneousSubmodule σ k 1
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    rw [toralLinearMap_apply, toralCoordinates_linear]
    exact isHomogeneous_X _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ h => rw [map_smul, map_zsmul]; exact (homogeneousSubmodule σ k 1).toAddSubgroup.zsmul_mem h a

lemma toralCoordinates_symm_X (B : Module.Basis σ ℤ X) (i : σ) :
    (toralCoordinates k B).symm (MvPolynomial.X i) = toralLinear k (B i) :=
  (toralCoordinates k B).symm_apply_eq.mpr (toralCoordinates_linear k B i).symm

lemma homogeneous_of_linear_substitution (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hf : ∀ i, IsHomogeneous (f (MvPolynomial.X i)) 1) {p : MvPolynomial σ k} {d : ℕ}
    (hp : IsHomogeneous p d) : IsHomogeneous (f p) d := by
  have eq : aeval (fun i => f (MvPolynomial.X i)) = f := by ext; simp
  simpa only [one_mul, eq] using hp.aeval _ hf

lemma toralCoordinates_change_homogeneous (B : Module.Basis σ ℤ X)
    (B' : Module.Basis τ ℤ X) {p : toralAlgebra k X} {d : ℕ}
    (hp : IsHomogeneous (toralCoordinates k B p) d) :
    IsHomogeneous (toralCoordinates k B' p) d := by
  let f := (toralCoordinates k B').toAlgHom.comp (toralCoordinates k B).symm.toAlgHom
  have hf (i) : IsHomogeneous (f (MvPolynomial.X i)) 1 := by
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralCoordinates_symm_X]
    exact toralLinear_homogeneous B' _
  simpa [f] using homogeneous_of_linear_substitution f hf hp

variable (B : Module.Basis σ ℤ X) (P : RootDatum ι X Y)

def toralPolynomialAction (k : Type*) [Field k] (w : P.weylGroup) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  (toralCoordinates k B).toAlgHom.comp ((toralAction k P w).comp (toralCoordinates k B).symm.toAlgHom)

lemma toralPolynomialAction_homogeneous (w : P.weylGroup) {p : MvPolynomial σ k} {d : ℕ}
    (hp : IsHomogeneous p d) : IsHomogeneous (toralPolynomialAction B P k w p) d := by
  apply homogeneous_of_linear_substitution _ _ hp
  intro i
  simp only [toralPolynomialAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    toralCoordinates_symm_X, toralAction_linear]
  exact toralLinear_homogeneous B _

lemma toralPolynomialAction_component (w : P.weylGroup) (p : MvPolynomial σ k) (d : ℕ) :
    toralPolynomialAction B P k w (homogeneousComponent d p) =
      homogeneousComponent d (toralPolynomialAction B P k w p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have h := isHomogeneous_monomial (d := u) a rfl
    rw [homogeneousComponent_of_mem h, homogeneousComponent_of_mem
      (toralPolynomialAction_homogeneous B P w h)]
    split <;> simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

lemma toralInvariants_component (f : toralInvariants k P) (d : ℕ) :
    (toralCoordinates k B).symm (homogeneousComponent d (toralCoordinates k B f.val)) ∈
      toralInvariants k P := by
  intro w
  apply (toralCoordinates k B).injective
  simpa only [toralPolynomialAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply, f.property w] using
    toralPolynomialAction_component B P w (toralCoordinates k B f.val) d

lemma toralAction_degree (w : P.weylGroup) (x : toralAlgebra k X) :
    (toralCoordinates k B (toralAction k P w x)).totalDegree ≤ (toralCoordinates k B x).totalDegree := by
  let p := toralCoordinates k B x
  have h : (toralPolynomialAction B P k w p).totalDegree ≤ p.totalDegree := by
    rw [← mem_restrictTotalDegree]
    have eq := congrArg (toralPolynomialAction B P k w) (sum_homogeneousComponent p)
    rw [← eq, map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [mem_restrictTotalDegree]
    exact (toralPolynomialAction_homogeneous B P w
      (homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simpa [toralPolynomialAction, p] using h

end Langlands.Ngo
