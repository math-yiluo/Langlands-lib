import Langlands.Representation.RealReductive.AdjointEndExp
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.CompactCartanExteriorWeights
import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Algebra.HarishChandra.CyclicLocalNilpotence

/-! # Exponentiating finite-dimensional Lie actions at a compact Cartan -/

noncomputable section
open NormedSpace Langlands.Archimedean
open scoped TensorProduct Nat
set_option autoImplicit false
namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] AdjointEnd.normedRing AdjointEnd.normedAlgebra AdjointEnd.completeSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The exponential of an endomorphism, using the canonical complex module topology. -/
def lieActionExponential (T : Module.End ℂ V) : Module.End ℂ V := exp T

theorem lieActionExponential_apply_of_eq_smul {T : Module.End ℂ V} {x : V} {a : ℂ}
    (hx : T x = a • x) : lieActionExponential T x = Complex.exp a • x := by
  let b := Module.finBasis ℂ V
  let ev := b.equivFun.toLinearMap.comp (LinearMap.applyₗ (R := ℂ) (M := V) (M₂ := V) x)
  have he (n : ℕ) : (T ^ n) x = a ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) T).map
    ev.toAddMonoidHom ev.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => ev ((n !⁻¹ : ℂ) • T ^ n)) (ev (exp T)) at hs
  have hev (S : Module.End ℂ V) : ev S = b.equivFun (S x) := rfl
  simp only [LinearMap.smul_apply, map_smul, hev, he, smul_smul] at hs
  have ht := hs.unique ((exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const (b.equivFun x))
  apply b.equivFun.injective
  rw [map_smul, Complex.exp_eq_exp_ℂ]
  exact ht

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- Exponentiating a Lie action intertwines the action with its adjoint twist. -/
theorem lieActionExponential_mul (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X Y : L) :
    lieActionExponential (d X) * d Y = d (expAd L X Y) * lieActionExponential (d X) := by
  let A := LieAlgebra.ad ℂ L X
  let J := (d.toLinearMap.comp (LinearMap.applyₗ (R := ℂ) (M := L) (M₂ := L) Y)).toContinuousLinearMap
  let f (z : ℂ) := exp (z • -d X) * J (exp (z • A)) * exp (z • d X)
  have hf (z : ℂ) : HasDerivAt f 0 z := by
    have h₁ := hasDerivAt_exp_smul_const (-d X) z
    have h₂ := J.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)
    have h₃ := hasDerivAt_exp_smul_const' (d X) z
    have he (T : Module.End ℂ L) : J (A * T) = d X * J T - J T * d X :=
      d.map_lie X (T Y)
    rw [he] at h₂
    have h : HasDerivAt f ((exp (z • -d X) * -d X * J (exp (z • A)) +
        exp (z • -d X) * (d X * J (exp (z • A)) - J (exp (z • A)) * d X)) * exp (z • d X) +
        exp (z • -d X) * J (exp (z • A)) * (d X * exp (z • d X))) z := (h₁.mul h₂).mul h₃
    convert h using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 1 0
  have hJ (T : Module.End ℂ L) : J T = d (T Y) := rfl
  simp only [f, one_smul, zero_smul, exp_zero, one_mul, mul_one, hJ, Module.End.one_apply] at he
  let := NormedAlgebra.restrictScalars ℚ ℂ (Module.End ℂ V)
  change exp (d X) * d Y = d (exp A Y) * exp (d X)
  rw [← he, ← mul_assoc, ← mul_assoc, ← exp_add_of_commute (Commute.refl (d X)).neg_right,
    add_neg_cancel, exp_zero, one_mul]

namespace RealReductiveGroup

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem lieActionExponential_mul_exp (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : R.lieAlgebra) (Y : R.complexLieAlgebra) :
    lieActionExponential (d ((1 : ℂ) ⊗ₜ[ℝ] X)) * d Y =
      d (R.complexAdjoint (R.exp X) Y) * lieActionExponential (d ((1 : ℂ) ⊗ₜ[ℝ] X)) := by
  have he := lieActionExponential_mul d ((1 : ℂ) ⊗ₜ[ℝ] X) Y
  rw [← R.complexAdjointUnits_exp] at he
  exact he

theorem lieActionExponential_eq_one_of_period {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {x : V} {μ : 𝔱 →ₗ[ℝ] ℂ}
    (hμ : R.IsAnalyticallyIntegral 𝔱 μ) (hx : x ∈ R.compactCartanWeightSpace d μ)
    (hcyc : cyclicLieSubmodule d x = ⊤) (X : 𝔱) (hX : R.exp X = 1) :
    lieActionExponential (d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) = 1 := by
  let T := lieActionExponential (d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)))
  obtain ⟨ξ, _, hξ⟩ := hμ
  have he : Complex.exp (μ X) = 1 := by simpa using (hξ X 1 hX.symm).symm
  have hfix : T x = x := by
    rw [show T x = _ from lieActionExponential_apply_of_eq_smul
      ((R.mem_compactCartanWeightSpace.mp hx) X), he, one_smul]
  have hs : cyclicLieSubmodule d x ≤ (T - 1).ker := by
    refine cyclicLieSubmodule_le_of_stable d _ (fun Y y hy => ?_) (by simp [hfix])
    have hc : T * d Y = d Y * T := by
      simpa only [hX, map_one, one_apply_eq_self] using
        R.lieActionExponential_mul_exp d X Y
    change (T - 1) (d Y y) = 0
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy ⊢
    exact (LinearMap.congr_fun hc y).trans (congrArg (d Y) hy)
  rw [hcyc, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hs
  exact hs

end RealReductiveGroup
end Langlands.RealReductive
