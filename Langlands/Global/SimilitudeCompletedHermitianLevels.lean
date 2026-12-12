import Langlands.Global.SimilitudeCompletedHermitianChart
import Langlands.Global.SimilitudeHermitianKernelChart

/-! # The completed Hermitian model realizes the kernel order levels -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AlgebraicGeometry
open Langlands.Global Langlands.Shimura.KottwitzUnramified Langlands.GroupScheme.HermitianMatrix
open Langlands.GroupScheme
open scoped NumberField TensorProduct CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "Qv" v:max => FiniteCompletion ℚ v
local notation "Ov" v:max => adicCompletionIntegers ℚ v
local notation "Sv" v:max E:max => Ov v ⊗[𝓞 ℚ] (𝓞 E)
local notation "Lv" v:max E:max => (Sv v E) ⊗[Ov v] Qv v

private local instance (priority := high) (v : Global.FinitePlace ℚ) : Algebra ℚ (Qv v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {v : Global.FinitePlace ℚ} {n : ℕ}

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

local notation "E₀" => RationalCenter B

variable (φ : PlaceCharts (RationalCenter B) B v n)
  {c : (Ov v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B)) ≃ₐ[Ov v] (Ov v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))}
  (hc : Function.Involutive c) (H : Form (RingModel.coefficientInvolution hc) (Fin n))

local notation "C" => completedHermitianMatrixChart φ
local notation "Hₖ" => RingModel.tensorForm hc H (CommAlgCat.of (Ov v) (Qv v))

variable [Module.Finite (Ov v) (Ov v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))]
  [Module.Projective (Ov v) (Ov v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))] [Nonempty (Fin n)]
  (h₂ : IsUnit (2 : Ov v))
  {τ : AlgebraInvolution (Qv v) (Qv v ⊗[ℚ] B)} {U : Subgroup τ.similitudes}

set_option quotPrecheck false in
local notation "Gₖ" => (GroupScheme.baseChange (Spec.algebraMap (Ov v) (Qv v))).obj
  (RingModel.groupScheme hc H)
local notation "M" => RingModel.integralModel hc H (Qv v) h₂

/-- The generic Hermitian model identifies with the subgroup cut out by
multiplier one and determinant one in the given matrix chart. -/
def completedHermitianKernelEquiv
    (hchart : ∀ x : Qv v ⊗[ℚ] B, C (τ x) =
      ((Hₖ).gram.inv : Matrix (Fin n) (Fin n) (Lv v E₀)) *
        HermitianMatrix.adjoint (RingModel.tensorInvolution hc (CommAlgCat.of (Ov v) (Qv v)))
          (C x) * (Hₖ).gram.val)
    (hU : ∀ g : τ.similitudes, g ∈ U ↔
      τ.multiplier g = 1 ∧ (C (τ.underlyingUnit g : Qv v ⊗[ℚ] B)).det = 1) :
    rationalPoints (Gₖ) ≃* U :=
  (RingModel.baseChangeMatrixEquiv hc H (Qv v)).trans
    (specialUnitaryChartEquiv τ (Hₖ) (C) hchart hU).symm

/-- In a Hermitian adjoint chart with integral Gram matrix, the integral points
and principal congruence points realize the completed-order subgroups of the
multiplier-one and determinant-one kernel. -/
theorem exists_equiv_completedHermitianOrderLevels
    (hchart : ∀ x : Qv v ⊗[ℚ] B, C (τ x) =
      ((Hₖ).gram.inv : Matrix (Fin n) (Fin n) (Lv v E₀)) *
        HermitianMatrix.adjoint (RingModel.tensorInvolution hc (CommAlgCat.of (Ov v) (Qv v)))
          (C x) * (Hₖ).gram.val)
    (hU : ∀ g : τ.similitudes, g ∈ U ↔
      τ.multiplier g = 1 ∧ (C (τ.underlyingUnit g : Qv v ⊗[ℚ] B)).det = 1)
    (Λ : Subring B)
    (horder : (integralMatrices (RationalCenter B) v n).comap
      (rationalCenterChartEquiv φ).toRingHom = localCompletedOrder Λ v) :
    ∃ e : rationalPoints (Gₖ) ≃* U,
      (M).integralPoints.map e.toMonoidHom =
        (τ.orderCongruenceSubgroup (localCompletedOrder Λ v) 1).subgroupOf U ∧
      ∀ (k : ℕ+) (N : ℕ), IsLocalRing.maximalIdeal (Ov v) ^ (k : ℕ) = Ideal.span {(N : Ov v)} →
        ((M).congruenceSubgroupAt k).map e.toMonoidHom =
          (τ.orderCongruenceSubgroup (localCompletedOrder Λ v) N).subgroupOf U := by
  let ψ := specialUnitaryChartEquiv τ (Hₖ) (C) hchart hU
  have hψ (x : U) : (ψ x).1.val = C (τ.underlyingUnit x.1 : Qv v ⊗[ℚ] B) := rfl
  refine ⟨completedHermitianKernelEquiv φ hc H hchart hU, ?_, ?_⟩
  · rw [completedHermitianKernelEquiv,
      RingModel.map_integralPoints_eq_orderCongruenceSubgroup hc H (C) ψ hψ h₂,
      matrixOrder_completedHermitianMatrixChart φ, horder]
  · intro k N hN
    rw [completedHermitianKernelEquiv,
      RingModel.map_congruenceSubgroupAt_eq_orderCongruenceSubgroup hc H (C) ψ hψ h₂ k N hN,
      matrixOrder_completedHermitianMatrixChart φ, horder]

end Langlands.Shimura.AlgebraInvolution
