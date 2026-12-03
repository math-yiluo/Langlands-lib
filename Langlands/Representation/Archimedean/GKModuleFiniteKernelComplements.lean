import Langlands.Representation.Archimedean.GKModuleOrthogonal
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Invariant complements from finite-dimensional polynomial kernels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.GKModuleOrthogonal

open ComplexTemperedComplement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem commute_aeval {S T : Module.End ℂ V} (h : Commute S T) (p : Polynomial ℂ) :
    Commute S (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right c S).mul_right (h.pow_right n)

variable (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
  (hB : ∀ v : V, B v v = 0 → v = 0)
  (T : Module.End ℂ V) (hT : ∀ x y, B (T x) y = B x (T y))
  (hAnn : ∀ v, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0)
  (hFinite : ∀ p : Polynomial ℂ, p.Monic → Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T p)))

include hB hT hAnn hFinite in
/-- A subspace invariant under a locally finite self-adjoint operator has an algebraic
orthogonal complement if the monic polynomial kernels are finite-dimensional. -/
theorem isCompl_orth_of_finite_polynomialKernels (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, T v ∈ U) :
    IsCompl U (orth B U) := by
  refine IsCompl.of_eq (inf_orth_eq_bot B hB U) (eq_top_iff.mpr ?_)
  intro v _
  obtain ⟨p, hp, hpv⟩ := hAnn v
  let S := U ⊓ LinearMap.ker (Polynomial.aeval T p)
  let : Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T p)) := hFinite p hp
  let : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le inf_le_right
  let u := orthProj B hB S v
  have hu : u ∈ S := orthProj_mem B hB S v
  have hvu : v - u ∈ orth B S := sub_orthProj_mem B hB S v
  have hpu : Polynomial.aeval T p (v - u) = 0 := by
    rw [map_sub, hpv, LinearMap.mem_ker.mp hu.2, sub_zero]
  have huv : v - u ∈ orth B U := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := hAnn w
    let S' := U ⊓ LinearMap.ker (Polynomial.aeval T q)
    let : Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T q)) := hFinite q hq
    let : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le inf_le_right
    have hS' (x : V) (hx : x ∈ S') : T x ∈ S' := by
      refine ⟨hU x hx.1, LinearMap.mem_ker.mpr ?_⟩
      rw [← Module.End.mul_apply, (commute_aeval (Commute.refl T) q).eq.symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hx.2, map_zero]
    let P := orthProj B hB S'
    have hPT : Commute P T := by
      apply LinearMap.ext
      intro x
      change P (T x) = T (P x)
      refine orthProj_unique B hB S'
        (orthProj_mem B hB S' _) (hS' _ (orthProj_mem B hB S' _))
        (sub_orthProj_mem B hB S' _) ?_
      intro y hy
      rw [← map_sub, hT]
      exact sub_orthProj_mem B hB S' x _ (hS' y hy)
    have hP : P (v - u) ∈ S' := orthProj_mem B hB S' _
    have hPS : P (v - u) ∈ S := by
      refine ⟨hP.1, LinearMap.mem_ker.mpr ?_⟩
      rw [← Module.End.mul_apply, (commute_aeval hPT p).eq.symm,
        Module.End.mul_apply, hpu, map_zero]
    have hzero := sub_orthProj_mem B hB S' (v - u) (P (v - u)) hP
    rw [map_sub, LinearMap.sub_apply, hvu _ hPS, zero_sub, neg_eq_zero] at hzero
    have h := sub_orthProj_mem B hB S' (v - u) w ⟨hw, LinearMap.mem_ker.mpr hqw⟩
    rwa [hB _ hzero, sub_zero] at h
  have hv : v = u + (v - u) := by abel
  rw [hv]
  exact Submodule.add_mem_sup hu.1 huv

/-- The projection onto an invariant subspace along its algebraic orthogonal complement. -/
def orthProjectionOfFinitePolynomialKernels (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, T v ∈ U) : V →ₗ[ℂ] U :=
  U.projectionOnto (orth B U)
    (isCompl_orth_of_finite_polynomialKernels B hB T hT hAnn hFinite U hU)

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}

include hB hT hAnn hFinite in
/-- The finite-dimensional kernel argument supplies simultaneous invariant complements if
the form has adjoints for the Lie action and transforms by scalars under the group action. -/
theorem hasInvariantComplements_of_finite_polynomialKernels
    (hstable : ∀ U : Submodule ℂ V, (∀ X : L, ∀ v ∈ U, π X v ∈ U) → ∀ v ∈ U, T v ∈ U)
    (hGroup : ∀ k : K, ∃ c : ℂ, ∀ x y, B (ρ k x) (ρ k y) = c * B x y)
    (hLie : ∀ X : L, ∃ (Y : L) (c : ℂ), ∀ v w : V,
      B (π X v) w = B v (π Y w) + c * B v w) :
    HasInvariantComplements ρ π := by
  intro U hUK hUL
  refine ⟨orth B U, ?_, orth_lie_invariant B hLie U hUL,
    isCompl_orth_of_finite_polynomialKernels B hB T hT hAnn hFinite U (hstable U hUL)⟩
  intro k x hx y hy
  obtain ⟨c, hc⟩ := hGroup k
  have hy' : ρ k (ρ k⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  calc
    B (ρ k x) y = B (ρ k x) (ρ k (ρ k⁻¹ y)) := by rw [hy']
    _ = c * B x (ρ k⁻¹ y) := hc _ _
    _ = 0 := by rw [hx _ (hUK k⁻¹ y hy), mul_zero]

end Langlands.Archimedean.GKModuleOrthogonal
