import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Density of finite vectors for a compact unitary action -/

noncomputable section

open Function InnerProductSpace MeasureTheory Module.End Set
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (ν : Measure K) [IsProbabilityMeasure ν]
  (ρ : K →* (V →L[ℂ] V))

/-- The compact average of the rank-one operators formed from a vector and
its translates. -/
def compactRankOneAverage (v : V) : V →L[ℂ] V :=
  ∫ k, rankOne ℂ (ρ k v) (ρ k v) ∂ν

variable (hc : IsContinuousRepresentation ρ)

omit [IsTopologicalGroup K] [CompleteSpace V] in
include hc in
private theorem integrable_orbitRankOne (v : V) :
    Integrable (fun k ↦ rankOne ℂ (ρ k v) (ρ k v)) ν := by
  have hv : Continuous (fun k ↦ ρ k v) := hc.comp (continuous_id.prodMk continuous_const)
  simp_rw [rankOne_def']
  exact (((ContinuousLinearMap.toSpanSingletonLIE ℂ V).continuous.comp hv).clm_comp
    ((innerSL ℂ).continuous.comp hv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup K] [CompleteSpace V] in
include hc in
private theorem integrable_orbitRankOne_apply (v w : V) :
    Integrable (fun k ↦ ⟪ρ k v, w⟫_ℂ • ρ k v) ν :=
  (ContinuousLinearMap.apply ℂ V w).integrable_comp (integrable_orbitRankOne ν ρ hc v)

omit [IsTopologicalGroup K] in
include hc in
private theorem compactRankOneAverage_apply (v w : V) :
    compactRankOneAverage ν ρ v w = ∫ k, ⟪ρ k v, w⟫_ℂ • ρ k v ∂ν := by
  exact ((ContinuousLinearMap.apply ℂ V w).integral_comp_comm (integrable_orbitRankOne ν ρ hc v)).symm

omit [IsTopologicalGroup K] in
include hc in
private theorem isCompactOperator_compactRankOneAverage (v : V) :
    IsCompactOperator (compactRankOneAverage ν ρ v) := by
  let S := compactOperator (RingHom.id ℂ) V V
  have hclosed : IsClosed (S : Set (V →L[ℂ] V)) := isClosed_setOfPred_isCompactOperator
  change (∫ k, rankOne ℂ (ρ k v) (ρ k v) ∂ν) ∈ S
  refine (S.restrictScalars ℝ).convex.integral_mem hclosed
    (Filter.Eventually.of_forall fun k ↦ ?_) (integrable_orbitRankOne ν ρ hc v)
  change IsCompactOperator (rankOne ℂ (ρ k v) (ρ k v))
  rw [rankOne_def']
  have hId : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) := isCompactOperator_id
  exact (hId.comp_clm (innerSL ℂ (ρ k v))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (ρ k v))

omit [IsTopologicalGroup K] in
include hc in
private theorem isSymmetric_compactRankOneAverage (v : V) :
    (compactRankOneAverage ν ρ v).IsSymmetric := by
  intro x y
  have hI := integrable_orbitRankOne_apply ν ρ hc v
  change ⟪compactRankOneAverage ν ρ v x, y⟫_ℂ = ⟪x, compactRankOneAverage ν ρ v y⟫_ℂ
  rw [← inner_conj_symm, compactRankOneAverage_apply ν ρ hc v x,
    compactRankOneAverage_apply ν ρ hc v y, ← integral_inner (hI x), ← integral_inner (hI y),
    ← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [inner_smul_right, inner_smul_right, map_mul, inner_conj_symm, inner_conj_symm, mul_comm]

variable (hρ : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)

include hc hρ in
private theorem compactRankOneAverage_commute [ν.IsMulLeftInvariant] (v w : V) (k : K) :
    compactRankOneAverage ν ρ v (ρ k w) = ρ k (compactRankOneAverage ν ρ v w) := by
  have hI := integrable_orbitRankOne_apply ν ρ hc v w
  rw [compactRankOneAverage_apply ν ρ hc, compactRankOneAverage_apply ν ρ hc,
    ← (ρ k).integral_comp_comm hI]
  calc
    _ = ∫ a, ⟪ρ (k * a) v, ρ k w⟫_ℂ • ρ (k * a) v ∂ν :=
      (integral_mul_left_eq_self _ k).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
      simp only [map_mul, mul_apply_eq_comp, hρ, map_smul])

omit [IsTopologicalGroup K] in
include hc in
private theorem compactRankOneAverage_ne_zero [ν.IsOpenPosMeasure] {v : V} (hv : v ≠ 0) :
    compactRankOneAverage ν ρ v ≠ 0 := by
  let p (k : K) := ‖⟪v, ρ k v⟫_ℂ‖ ^ 2
  have hp : Continuous p := (continuous_const.inner
    (hc.comp (continuous_id.prodMk continuous_const))).norm.pow 2
  have hp1 : p 1 ≠ 0 := by simp [p, hv]
  have hpos := hp.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace p) (fun k ↦ sq_nonneg _) hp1 (μ := ν)
  have hI := integrable_orbitRankOne_apply ν ρ hc v v
  have he : RCLike.re ⟪v, compactRankOneAverage ν ρ v v⟫_ℂ = ∫ k, p k ∂ν := by
    rw [compactRankOneAverage_apply ν ρ hc, ← integral_inner hI, ← integral_re (hI.const_inner v)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [inner_smul_right, ← inner_conj_symm (ρ k v) v, mul_comm, Complex.mul_conj']
    rw [← Complex.ofReal_pow]
    rfl
  intro h
  exact hpos.ne' (by simpa [h] using he.symm)

include hc hρ in
/-- In a jointly continuous unitary Hilbert action of a compact group,
vectors with finite-dimensional orbit span are dense. -/
theorem dense_finiteVectors_of_compactUnitary [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] :
    Dense {v : V | FiniteVectors.IsFiniteVector
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ) v} := by
  let σ : Representation ℂ K V := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ
  let W := (FiniteVectors.subrepresentation σ).toSubmodule
  let : CompleteSpace W.topologicalClosure := (Submodule.isClosed_topologicalClosure W).completeSpace_coe
  rw [dense_iff_closure_eq]
  change (W.topologicalClosure : Set V) = univ
  suffices h : Wᗮ = ⊥ by
    rw [← Submodule.orthogonal_closure, Submodule.orthogonal_eq_bot_iff] at h
    simp [h]
  apply (Submodule.eq_bot_iff Wᗮ).mpr
  intro v hv
  by_contra hv0
  let Q := compactRankOneAverage ν ρ v
  have hQ := isCompactOperator_compactRankOneAverage ν ρ hc v
  have hQs := isSymmetric_compactRankOneAverage ν ρ hc v
  have hQ0 := compactRankOneAverage_ne_zero ν ρ hc hv0
  have heigen : ∃ z : ℂ, HasEigenvalue Q.toLinearMap z ∧ z ≠ 0 := by
    by_contra! h
    exact hQ0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hQ hQs).mp h)
  obtain ⟨z, hz, hz0⟩ := heigen
  obtain ⟨u, hu, hu0⟩ := hz.exists_hasEigenvector
  have hu' : Q u = z • u := mem_eigenspace_iff.mp hu
  let S : Subrepresentation σ :=
    { toSubmodule := eigenspace Q.toLinearMap z
      apply_mem_toSubmodule := by
        intro k w hw
        apply mem_eigenspace_iff.mpr
        change Q (ρ k w) = z • ρ k w
        rw [compactRankOneAverage_commute ν ρ hc hρ]
        change ρ k (Q w) = _
        rw [show Q w = z • w from mem_eigenspace_iff.mp hw, map_smul] }
  let : FiniteDimensional ℂ S.toSubmodule := ContinuousLinearMap.finite_dimensional_eigenspace hQ z hz0
  have huW : u ∈ W := FiniteVectors.isFiniteVector_of_mem σ S hu
  have hvk (k : K) : ρ k v ∈ Wᗮ := by
    apply (Submodule.mem_orthogonal W _).mpr
    intro w hw
    have h := hρ k (ρ k⁻¹ w) v
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
    exact h.trans (Submodule.inner_right_of_mem_orthogonal
      ((FiniteVectors.subrepresentation σ).apply_mem_toSubmodule k⁻¹ hw) hv)
  have hQu : Q u ∈ Wᗮ := by
    apply (Submodule.mem_orthogonal W _).mpr
    intro w hw
    have hI := integrable_orbitRankOne_apply ν ρ hc v u
    rw [show Q u = _ from compactRankOneAverage_apply ν ρ hc v u, ← integral_inner hI]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k ↦ by
      change ⟪w, ⟪ρ k v, u⟫_ℂ • ρ k v⟫_ℂ = 0
      rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal hw (hvk k), mul_zero])
  have huorth : u ∈ Wᗮ := by
    have h := (Wᗮ).smul_mem z⁻¹ hQu
    rwa [hu', inv_smul_smul₀ hz0] at h
  exact hu0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal huW huorth))

end Langlands.Archimedean
