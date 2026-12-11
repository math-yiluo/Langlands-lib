import Langlands.Representation.Archimedean.RealAdjointCentralizerWeightedSliceAction

/-! # Infinitesimal invariance of the square-root slice weight -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

omit [FiniteDimensional ℝ L] in
private theorem adjointCentralizerTransverseAction_map_lie (u x : Z) :
    adjointCentralizerTransverseAction s ⁅u, x⁆ =
      adjointCentralizerTransverseAction s u * adjointCentralizerTransverseAction s x -
        adjointCentralizerTransverseAction s x * adjointCentralizerTransverseAction s u := by
  ext v
  simp only [LinearMap.sub_apply, Submodule.coe_sub, coe_adjointCentralizerTransverseAction_apply]
  exact lie_lie (u : L) (x : L) (v : L)

omit [FiniteDimensional ℝ L] in
private theorem trace_transverse_lie_mul_inverse (u x : Z) (a : P ≃ₗ[ℝ] P)
    (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x) :
    LinearMap.trace ℝ P (adjointCentralizerTransverseAction s ⁅u, x⁆ *
      (a.symm : P →ₗ[ℝ] P)) = 0 := by
  let U := adjointCentralizerTransverseAction s u
  have hleft : (a.symm : P →ₗ[ℝ] P) * (a : P →ₗ[ℝ] P) = 1 :=
    LinearMap.ext fun v ↦ a.symm_apply_apply v
  have hright : (a : P →ₗ[ℝ] P) * (a.symm : P →ₗ[ℝ] P) = 1 :=
    LinearMap.ext fun v ↦ a.apply_symm_apply v
  have hcycle :
      LinearMap.trace ℝ P ((a : P →ₗ[ℝ] P) * U * (a.symm : P →ₗ[ℝ] P)) =
        LinearMap.trace ℝ P U := by
    rw [LinearMap.trace_mul_comm ℝ ((a : P →ₗ[ℝ] P) * U), ← mul_assoc, hleft, one_mul]
  rw [adjointCentralizerTransverseAction_map_lie, ← ha, sub_mul, map_sub,
    mul_assoc U, hright, mul_one, hcycle, sub_self]

/-- The derivative of the slice weight in every infinitesimal centralizer orbit
direction vanishes wherever the transverse action is invertible. -/
theorem fderiv_realAdjointCentralizerSliceWeight_lie_eq_zero (u : Z) {z : Z}
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) :
    fderiv ℝ (realAdjointCentralizerSliceWeight s) z ⁅u, z⁆ = 0 := by
  let x : Z := ⟨s, lie_self s⟩ + z
  have hs : ⁅u, (⟨s, lie_self s⟩ : Z)⁆ = 0 := by
    apply Subtype.ext
    change ⁅(u : L), s⁆ = 0
    have hu : ⁅s, (u : L)⁆ = 0 := u.2
    rw [← lie_skew, hu, neg_zero]
  have hzx : ⁅u, x⁆ = ⁅u, z⁆ := by
    change ⁅u, (⟨s, lie_self s⟩ : Z) + z⁆ = _
    rw [lie_add, hs, zero_add]
  let a := LinearMap.GeneralLinearGroup.toLinearEquiv hz.unit
  have ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x := hz.unit_spec
  have hdet := adjointTransverseDeterminant_ne_zero_of_isUnit hz
  have hδ := ((contDiffAt_adjointTransverseWeight hdet).differentiableAt (by simp)).hasFDerivAt
  have ht := (hasFDerivAt_id (𝕜 := ℝ) z).const_add (⟨s, lie_self s⟩ : Z)
  have h := DFunLike.congr_fun (hδ.comp z ht).fderiv ⁅u, z⁆
  change fderiv ℝ (realAdjointCentralizerSliceWeight s) z ⁅u, z⁆ =
    fderiv ℝ (adjointTransverseWeight s) x ⁅u, z⁆ at h
  rw [h, fderiv_adjointTransverseWeight_apply hdet, ← hzx,
    (hasDerivAt_log_adjointTransverseDeterminant a ha ⁅u, x⁆).deriv,
    trace_transverse_lie_mul_inverse u x a ha, mul_zero]

private theorem localScalarMultiplier_vectorFieldDivergenceTest_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω)
    {δ : E → ℝ} (hδ : ContDiffOn ℝ ∞ δ Ω)
    (hδW : ∀ x ∈ Ω, fderiv ℝ δ x (W x) = 0) (f : 𝓓(Ω, ℝ)) :
    localScalarMultiplierCLM hδ (vectorFieldDivergenceTest hW f) =
      vectorFieldDivergenceTest hW (localScalarMultiplierCLM hδ f) := by
  ext x
  by_cases hx : x ∈ Ω
  · have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
    have hd := ((hδ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hmul := (hf.mul hd).fderiv
    change fderiv ℝ (fun y ↦ f y * δ y) x = _ at hmul
    have hcoe : (localScalarMultiplierCLM hδ f : E → ℝ) = fun y ↦ f y * δ y :=
      funext (localScalarMultiplierCLM_apply hδ f)
    rw [localScalarMultiplierCLM_apply, vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply,
      localScalarMultiplierCLM_apply, hcoe, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul, hδW x hx, mul_zero]
    ring
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

/-- Multiply a real adjoint slice distribution by the square-root transverse weight. -/
def realAdjointCentralizerWeightedSliceDistribution {V : Opens Z}
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (S : 𝓓'(V, ℂ)) : 𝓓'(V, ℂ) :=
  S.comp (localScalarMultiplierCLM (contDiffOn_realAdjointCentralizerSliceWeight hx))

/-- Multiplication by the affine square-root weight preserves infinitesimal
adjoint invariance of the slice distribution. -/
theorem isInvariantUnderLinearFields_weightedSliceDistribution {V : Opens Z}
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    {S : 𝓓'(V, ℂ)} (hS : IsInvariantUnderLinearFields continuousRealLieAdjoint S) :
    IsInvariantUnderLinearFields continuousRealLieAdjoint
      (realAdjointCentralizerWeightedSliceDistribution hx S) := by
  intro u
  apply DFunLike.ext
  intro f
  let hδ := contDiffOn_realAdjointCentralizerSliceWeight hx
  let hW : ContDiffOn ℝ ∞ (continuousRealLieAdjoint u) V :=
    (continuousRealLieAdjoint u).contDiff.contDiffOn
  change S (localScalarMultiplierCLM hδ (vectorFieldDivergenceTest hW f)) = 0
  rw [localScalarMultiplier_vectorFieldDivergenceTest_comm hW hδ
    (fun z hz ↦ fderiv_realAdjointCentralizerSliceWeight_lie_eq_zero u (hx z hz))]
  exact DFunLike.congr_fun (hS u) (localScalarMultiplierCLM hδ f)

end Langlands.Archimedean
