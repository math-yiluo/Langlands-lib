import Langlands.Global.HermitianNullDiagonal
import Langlands.Global.SimilitudeCofiniteOrderTransport

/-! # The unitary group of the adjoint involution of a Hermitian line -/
noncomputable section
set_option autoImplicit false
open Langlands.Shimura
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]

/-- A nonsingular line coefficient with its adjoint involution. -/
structure IsFrameAdjoint (σ : AlgebraInvolution R D) (a : D)
    (τ : AlgebraInvolution R D) : Prop where
  unit : IsUnit a
  adjoint : ∀ x : D, σ x * a = a * τ x

namespace IsFrameAdjoint

variable {σ τ : AlgebraInvolution R D} {a : D}

theorem one (σ : AlgebraInvolution R D) : IsFrameAdjoint σ 1 σ :=
  ⟨isUnit_one, fun x => by rw [mul_one, one_mul]⟩

theorem twist (σ : AlgebraInvolution R D) (u : Dˣ) (hu : σ (u : D) = u) :
    IsFrameAdjoint σ (u : D) (σ.hermitianTwist u hu) := by
  refine ⟨u.isUnit, fun x => ?_⟩
  rw [AlgebraInvolution.hermitianTwist_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

variable (h : IsFrameAdjoint σ a τ)

include h in
theorem baseChange (S : Type) [CommRing S] [Algebra R S] :
    IsFrameAdjoint (σ.baseChange S) ((1 : S) ⊗ₜ[R] a) (τ.baseChange S) := by
  refine ⟨h.unit.map (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D), ?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    simp only [AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, h.adjoint]
  | add x y hx hy =>
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_add, add_mul, mul_add, hx, hy]

include h in
theorem frameLineGroup_eq : frameLineGroup σ a = τ.unitary := by
  ext g
  rw [τ.mem_unitary_iff]
  change σ g.val * a * g.val = a ↔ _
  rw [h.adjoint, mul_assoc]
  constructor
  · intro hg
    have he : τ g.val * g.val = 1 := h.unit.mul_left_cancel (hg.trans (mul_one a).symm)
    apply g.isUnit.mul_right_cancel
    rw [mul_assoc, he, mul_one, one_mul]
  · intro hg
    have he : τ g.val * g.val = 1 := by
      apply g.isUnit.mul_left_cancel
      rw [← mul_assoc, hg, one_mul, mul_one]
    rw [he, mul_one]

/-- Line isometries as unitary units, with the same underlying units in both directions. -/
def equiv (h : IsFrameAdjoint σ a τ) : frameLineGroup σ a ≃* τ.unitary :=
  MulEquiv.subgroupCongr h.frameLineGroup_eq

@[simp] theorem equiv_val (x : frameLineGroup σ a) : (h.equiv x).val = x.val := rfl

@[simp] theorem equiv_symm_val (x : τ.unitary) : (h.equiv.symm x).val = x.val := rfl

/-- The identification respects the subspace topologies from the ambient units. -/
def continuousEquiv [TopologicalSpace D] (h : IsFrameAdjoint σ a τ) :
    frameLineGroup σ a ≃ₜ* τ.unitary where
  toMulEquiv := h.equiv
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

end IsFrameAdjoint

variable {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B)
    (S : Type) [CommRing S] [Algebra ℚ S]

/-- Scalar extension on the unitary subgroup of the original algebra. -/
def extendUnitary : τ.unitary →* (τ.baseChange S).unitary where
  toFun x := ⟨Units.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] S ⊗[ℚ] B).toMonoidHom
    x.val, by
      rw [AlgebraInvolution.mem_unitary_iff]
      change (1 ⊗ₜ[ℚ] x.val.val) * τ.baseChange S (1 ⊗ₜ[ℚ] x.val.val) = 1
      rw [AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        (τ.mem_unitary_iff x.val).mp x.property]
      rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

variable {τ S} {σ : AlgebraInvolution ℚ B} {a : rationalLevels σ}

theorem IsFrameAdjoint.equiv_extendFrameLine (h : IsFrameAdjoint σ (a : B) τ)
    (S : Type) [CommRing S] [Algebra ℚ S] (x : frameLineGroup σ (a : B)) :
    (h.baseChange S).equiv (extendFrameLine σ a S x) = extendUnitary τ S (h.equiv x) := rfl

end Langlands.Global.WeilSiegel
