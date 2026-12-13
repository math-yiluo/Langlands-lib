import Langlands.Algebra.ReductiveAdjointCentralizer
import Langlands.Representation.Archimedean.NilpotentDiscriminantIntegrability

/-! # Local integrability of the inverse square-root adjoint discriminant -/

noncomputable section

open Filter LieAlgebra Module MeasureTheory Set
open scoped ContDiff Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

universe u

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "F" => inverseSqrtRealAdjointDiscriminant

private theorem finiteRealSpace_properties (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LocallyCompactSpace E ∧ SecondCountableTopology E ∧
      IsTopologicalAddGroup E ∧ T2Space E :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

section Centralizer

variable {s : L}
local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "s₀" => (Subtype.mk s (lie_self s) : Z)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance (priority := 1100) : PseudoMetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toPseudoMetricSpace
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable (s) in
/-- The inverse square-root discriminant in the affine centralizer slice. -/
def centralizerSliceInverseSqrt (w : Z) : ℝ :=
  inverseSqrtAdjointTransverseDeterminant s (s₀ + w) * F w

theorem inverseSqrt_realAdjointCentralizerSlice (hs : (ad ℝ L s).IsSemisimple)
    {d : ℕ} (b : Fin d → L) (p : (Fin d → ℝ) × Z) :
    F (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s) p) =
      centralizerSliceInverseSqrt s p.2 := by
  have hc : s₀ ∈ LieAlgebra.center ℝ Z := by
    apply (LieModule.mem_maxTrivSubmodule ℝ Z Z s₀).mpr
    intro y
    apply Subtype.ext
    change ⁅(y : L), s⁆ = 0
    rw [← lie_skew, show ⁅s, (y : L)⁆ = 0 from y.2, neg_zero]
  unfold realAdjointAffineSlice
  rw [← realAdjointParameterLieEquiv_apply, inverseSqrtRealAdjointDiscriminant_lieEquiv]
  change F ((s₀ + p.2 : Z) : L) = _
  rw [inverseSqrtRealAdjointDiscriminant_adjointCentralizer hs]
  unfold centralizerSliceInverseSqrt inverseSqrtRealAdjointDiscriminant
  rw [realAdjointDiscriminant_add_center hc]

variable [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 900000 in
/-- Local integrability at a point with invertible transverse block follows
from local integrability on the centralizer. -/
theorem integrableAtFilter_inverseSqrt_of_centralizer (hs : (ad ℝ L s).IsSemisimple)
    (z : Z) (hz : IsUnit (adjointCentralizerTransverseAction s (s₀ + z)))
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (hZ : LocallyIntegrable F ν) :
    IntegrableAtFilter F (𝓝 (s + realAdjointCentralizerInclusion s z)) μ := by
  let b := realAdjointCentralizerDirections s
  let : ProperSpace Z := FiniteDimensional.proper ℝ Z
  obtain ⟨hlc, hsc, hadd, ht2⟩ := finiteRealSpace_properties Z
  let j := realAdjointCentralizerInclusion s
  let J := realAdjointCentralizerSliceEquiv s hs z hz
  let U := Fin (finrank ℝ (ad ℝ L s).range) → ℝ
  obtain ⟨e, he0, _, heq, he, hi⟩ := exists_realAdjointAffineSlice_chart b s j z J
    isOpen_univ (mem_univ _) (realAdjointCentralizerSliceEquiv_apply s hs z hz)
  have hez : e (0,z) = s + realAdjointCentralizerInclusion s z := by
    rw [heq he0]
    simp [realAdjointAffineSlice, j, one_apply_eq_self]
  rw [← hez]
  refine integrableAtFilter_of_smooth_coordinates ((volume : Measure U).prod ν) μ J e he he0
    (g := fun p => centralizerSliceInverseSqrt s p.2)
    (fun p hp => by rw [heq hp, inverseSqrt_realAdjointCentralizerSlice hs]) ?_
  apply (integrableAtFilter_comp_snd_iff volume ν (0 : U) z _).mpr
  let T := fun w : Z => adjointTransverseDeterminant s (s₀ + w)
  have ht : Continuous T := (contDiff_adjointTransverseDeterminant s).continuous.comp
    (continuous_const.add continuous_id)
  have hopen : IsOpen {w | T w ≠ 0} := isOpen_ne_fun ht continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hopen.mem_nhds (show z ∈ {w | T w ≠ 0} from adjointTransverseDeterminant_ne_zero_of_isUnit hz))
  have hc := isCompact_closedBall z r
  refine ⟨_, Metric.closedBall_mem_nhds z hr, ?_⟩
  have hw : ContinuousOn (fun w => (Real.sqrt |T w|)⁻¹) (Metric.closedBall z r) :=
    (Real.continuous_sqrt.comp ht.abs).continuousOn.inv₀ fun w hw =>
      (Real.sqrt_pos.mpr (abs_pos.mpr (hball hw))).ne'
  exact IntegrableOn.continuousOn_mul hw (hZ.integrableOn_isCompact hc) hc

end Centralizer

set_option maxHeartbeats 1300000 in
/-- The inverse square root of the real adjoint discriminant, extended by
zero on the singular set, is locally integrable on a reductive Lie algebra. -/
theorem locallyIntegrable_inverseSqrtRealAdjointDiscriminant
    (hr : radical ℝ L = LieAlgebra.center ℝ L) [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [μ.IsAddHaarMeasure] : LocallyIntegrable F μ := by
  suffices h : ∀ n : ℕ, ∀ (M : Type u) [LieRing M] [LieAlgebra ℝ M]
      [FiniteDimensional ℝ M], finrank ℝ M = n → radical ℝ M = LieAlgebra.center ℝ M →
      ∀ [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [ν.IsAddHaarMeasure],
      LocallyIntegrable F ν from h _ L rfl hr μ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hdim hrad _ _ ν _
    let : IsKilling ℝ (M ⧸ LieAlgebra.center ℝ M) := isKilling_centerQuotient hrad
    by_cases hnon : Nontrivial (derivedSeries ℝ M 1)
    · let : Nontrivial (derivedSeries ℝ M 1) := hnon
      let : IsKilling ℝ (derivedSeries ℝ M 1) := isKilling_derived_of_radical_eq_center hrad
      apply locallyIntegrable_inverseSqrt_of_nonNilpotent ν
      intro x hn
      let s : M := adjointJordanSemisimpleElement (K := ℝ) x
      let Z := adjointCentralizer (K := ℝ) s
      let : NormedAddCommGroup Z := realLieAlgebraNorm Z
      let : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
      let : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
      let : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
      let : TopologicalSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace
      let : MeasurableSpace Z := borel Z
      obtain ⟨hlc, hsc, hadd, ht2⟩ := finiteRealSpace_properties Z
      let : BorelSpace Z := ⟨rfl⟩
      let t : Z := ⟨s, lie_self s⟩
      let z : Z := adjointJordanCentralizerPoint (K := ℝ) x - t
      have hsz : t + z = adjointJordanCentralizerPoint (K := ℝ) x := by simp [z]
      have hxs : s + realAdjointCentralizerInclusion s z = x := congrArg Subtype.val hsz
      have hs := isSemisimple_ad_adjointJordanSemisimpleElement (K := ℝ) x
      have hz : IsUnit (adjointCentralizerTransverseAction (K := ℝ) s (t + z)) := by
        rw [hsz]
        exact isUnit_adjointCentralizerTransverseAction_jordan x
      have hlt : finrank ℝ Z < n := hdim ▸ finrank_adjointCentralizer_lt
        (fun h => hn ((ad_adjointJordanSemisimpleElement_eq_zero_iff (K := ℝ) x).mp h))
      have hrZ := (hasCentralRadical_iff ℝ Z).mp (hasCentralRadical_adjointCentralizer hs)
      have hZ := ih _ hlt Z rfl hrZ Measure.addHaar
      rw [← hxs]
      exact integrableAtFilter_inverseSqrt_of_centralizer ν hs z hz Measure.addHaar hZ
    · have : Subsingleton (derivedSeries ℝ M 1) := not_nontrivial_iff_subsingleton.mp hnon
      have hf : (F : M → ℝ) = fun _ => F (0 : derivedSeries ℝ M 1) := by
        funext y
        unfold inverseSqrtRealAdjointDiscriminant
        rw [realAdjointDiscriminant_derivedPart, Subsingleton.elim (derivedPart (K := ℝ) y) 0]
      rw [hf]
      exact locallyIntegrable_const _

end Langlands.Archimedean
