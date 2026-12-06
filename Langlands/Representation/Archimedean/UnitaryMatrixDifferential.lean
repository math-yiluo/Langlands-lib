import Langlands.Representation.Archimedean.HarishChandraFiniteQuotient
import Langlands.Representation.Archimedean.FiniteMatrixRepresentation
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Entrywise differentiation of compact matrix actions -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.Archimedean.BGChase
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

local notation "K" => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The differential identity for a unitary compact action, expressed in
scalar coefficients along entrywise differentiable curves. -/
def HasUnitaryMatrixDifferential (ρ : Representation ℂ K V)
    (π : Mat →ₗ[ℂ] Module.End ℂ V) : Prop :=
  ∀ (γ : ℝ → K) (X : Mat), star X = -X → γ 0 = 1 →
    (∀ i j, HasDerivAt (fun t => (γ t : Mat) i j) (X i j) 0) →
    ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π X v)) 0

theorem finiteMatrix_hasUnitaryMatrixDifferential (A : FiniteMatrixRepresentation n) :
    HasUnitaryMatrixDifferential (A.group.comp Unitary.toUnits) A.lie.toLinearMap := by
  intro γ X hX h₀ hγ v ℓ
  apply A.derivative_coeff (fun t => Unitary.toUnits (γ t)) X (by rw [h₀, map_one]) hγ
  intro i j
  have h : HasDerivAt (fun t => (star (γ t : Mat)) i j) ((star X) i j) 0 := (hγ j i).star
  rw [hX, Matrix.neg_apply] at h
  exact h

theorem trivial_hasUnitaryMatrixDifferential :
    HasUnitaryMatrixDifferential (Representation.trivial ℂ K V) (0 : Mat →ₗ[ℂ] Module.End ℂ V) := by
  intro γ X _ _ _ v ℓ
  simpa only [Representation.trivial_apply, LinearMap.zero_apply, map_zero]
    using hasDerivAt_const (0 : ℝ) (ℓ v)

theorem continuous_coeff_tprod [FiniteDimensional ℂ E]
    (ρ : Representation ℂ K V) (τ : Representation ℂ K E)
    (hρ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hτ : ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k v))
    (z : V ⊗[ℂ] E) (ℓ : (V ⊗[ℂ] E) →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ ((ρ.tprod τ) k z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    let B := ((TensorProduct.mk ℂ V E).compr₂ ℓ).flip
    exact continuous_scalar_bilinear B (hτ w) (hρ v)
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw

theorem HasUnitaryMatrixDifferential.tprod [FiniteDimensional ℂ E]
    {ρ : Representation ℂ K V} {τ : Representation ℂ K E}
    {π : Mat →ₗ⁅ℂ⁆ Module.End ℂ V} {υ : Mat →ₗ⁅ℂ⁆ Module.End ℂ E}
    (hρ : HasUnitaryMatrixDifferential ρ π.toLinearMap)
    (hτ : HasUnitaryMatrixDifferential τ υ.toLinearMap) :
    HasUnitaryMatrixDifferential (ρ.tprod τ) (tensorLie π υ).toLinearMap := by
  intro γ X hX h₀ hγ z ℓ
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    let B := ((TensorProduct.mk ℂ V E).compr₂ ℓ).flip
    have h := hasDerivAt_scalar_bilinear B (hτ γ X hX h₀ hγ w) (hρ γ X hX h₀ hγ v)
    simp only [B, LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
      h₀, map_one, Module.End.one_apply] at h
    change HasDerivAt _ (ℓ (tensorLie π υ X (v ⊗ₜ[ℂ] w))) 0
    rw [tensorLie_tmul, map_add, add_comm]
    exact h
  | add v w hv hw =>
    simpa only [map_add] using hv.fun_add hw

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {τ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) E}
  {π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V}
  {υ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ E}

/-- A Lie intertwiner to a finite-dimensional representation intertwines
the unitary actions with the prescribed differentials. -/
theorem unitary_intertwines_of_differentials [FiniteDimensional ℂ E]
    (hρ : HasUnitaryMatrixDifferential ρ π) (hτ : HasUnitaryMatrixDifferential τ υ)
    (q : V →ₗ[ℂ] E) (hq : ∀ X v, q (π X v) = υ X (q v))
    (k : K) (v : V) : q (ρ k v) = τ k (q v) := by
  obtain ⟨X, hX, rfl⟩ := ComplexSphericalLieGroup.exists_skewExp_eq k
  let γ (t : ℝ) : K := skewExp (t • X) (star_real_smul_of_skew hX t)
  have hγadd (s t : ℝ) : γ (s + t) = γ s * γ t := skewExp_add_smul hX s t
  have hγ0 : γ 0 = 1 := skewExp_zero_smul hX
  have hγ1 : γ 1 = skewExp X hX := by apply Subtype.ext; simp [γ]
  let f (t : ℝ) := q (ρ (γ t) v) - τ (γ t) (q v)
  rw [← hγ1]
  apply sub_eq_zero.mp
  apply eq_zero_of_linear_coefficient_ode (υ X) f
  · intro t ℓ
    have h₁ := hasDerivAt_coefficient_of_additive_curve ρ γ hγadd (π X)
      (hρ γ X hX hγ0 (hasDerivAt_skewExp_entry hX)) v (ℓ.comp q) t
    have h₂ := hasDerivAt_coefficient_of_additive_curve τ γ hγadd (υ X)
      (hτ γ X hX hγ0 (hasDerivAt_skewExp_entry hX)) (q v) ℓ t
    simpa only [f, map_sub, LinearMap.comp_apply, hq] using h₁.fun_sub h₂
  · simp [f, hγ0]

/-- The complex linear span of skew-Hermitian matrices gives the converse
from compact intertwiners to intertwiners of the differential. -/
theorem unitary_differentials_intertwine (hρ : HasUnitaryMatrixDifferential ρ π)
    (hτ : HasUnitaryMatrixDifferential τ υ)
    (q : V →ₗ[ℂ] E) (hq : ∀ k v, q (ρ k v) = τ k (q v)) (X : Mat) (v : V) :
    q (π X v) = υ X (q v) := by
  have hs (Y : Mat) (hY : star Y = -Y) : q (π Y v) = υ Y (q v) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    let γ (t : ℝ) : K := skewExp (t • Y) (star_real_smul_of_skew hY t)
    have h₁ := hρ γ Y hY (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY) v (ℓ.comp q)
    have h₂ := hτ γ Y hY (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY) (q v) ℓ
    simp only [LinearMap.comp_apply, hq] at h₁
    rw [map_sub, h₁.unique h₂, sub_self]
  let Y : Mat := skewAdjointPart ℝ X
  let H : Mat := selfAdjointPart ℝ X
  let Z := (-Complex.I) • H
  have hY : star Y = -Y := skewAdjoint.mem_iff.mp (skewAdjointPart ℝ X).2
  have hH : star H = H := selfAdjoint.mem_iff.mp (selfAdjointPart ℝ X).2
  have hZ : star Z = -Z := by simp [Z, star_smul, hH, neg_smul]
  have hdec : X = Y + Complex.I • Z := by
    rw [show Complex.I • Z = H by simp [Z, smul_smul, Complex.I_mul_I]]
    exact (StarModule.selfAdjointPart_add_skewAdjointPart ℝ X).symm.trans (add_comm H Y)
  rw [hdec]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y hY, hs Z hZ]

end Langlands.Archimedean
