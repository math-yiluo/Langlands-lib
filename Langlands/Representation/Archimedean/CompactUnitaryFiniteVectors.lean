import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Compact-finite vectors in a unitary representation

Averaging the rank-one operator of a vector over its compact orbit gives a
compact symmetric intertwiner. Its nonzero eigenspaces give finite vectors.
-/

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : K →* (V →L[ℂ] V)) (μ : Measure K) [μ.IsHaarMeasure]

set_option backward.isDefEq.respectTransparency false in
include μ in
private theorem exists_averageRankOne (hc : IsContinuousRepresentation π)
    (hu : ∀ k v, ‖π k v‖ = ‖v‖) {w : V} (hw : w ≠ 0) :
    ∃ T : V →L[ℂ] V, IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ k v, T (π k v) = π k (T v)) ∧ T w ≠ 0 := by
  have hwc : Continuous (fun k : K => π k w) :=
    hc.comp (continuous_id.prodMk continuous_const)
  let A (k : K) := rankOne ℂ (π k w) (π k w)
  have hA : Continuous A :=
    ((smulRightL ℂ V V).continuous.comp ((innerSL ℂ).continuous.comp hwc)).clm_apply hwc
  let C := compactOperator (RingHom.id ℂ) V V
  have hAc (k : K) : A k ∈ C := by
    change IsCompactOperator (rankOne ℂ (π k w) (π k w))
    rw [rankOne_def']
    have hid : IsCompactOperator (_root_.id : ℂ → ℂ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    exact (hid.comp_clm (innerSL ℂ (π k w))).clm_comp (toSpanSingleton ℂ (π k w))
  let A' (k : K) : C := ⟨A k, hAc k⟩
  let : CompleteSpace C := completeSpace_coe_iff_isComplete.mpr
    (show IsClosed (C : Set (V →L[ℂ] V)) from isClosed_setOfPred_isCompactOperator).isComplete
  have hA' : Continuous A' := hA.subtype_mk hAc
  have hAi : Integrable A' μ :=
    hA'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T := (∫ k, A' k ∂μ).val
  have hT (v : V) : T v = ∫ k, A k v ∂μ := by
    let L : C →L[ℂ] V := (ContinuousLinearMap.apply ℂ V v).comp C.subtypeL
    change L (∫ k, A' k ∂μ) = ∫ k, L (A' k) ∂μ
    exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) L hAi).symm
  have hInt (v : V) : Integrable (fun k => A k v) μ :=
    (hA.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hComm (k : K) (v : V) : T (π k v) = π k (T v) := by
    rw [hT, hT, ← (π k).integral_comp_comm (hInt v),
      ← integral_mul_left_eq_self (fun l => A l (π k v)) k]
    apply integral_congr_ae
    filter_upwards [] with l
    have hInner := (LinearMap.norm_map_iff_inner_map_map (π k)).mp (hu k) (π l w) v
    simp only [A, map_mul, rankOne_apply, map_smul]
    change ⟪π k (π l w), π k v⟫_ℂ • π k (π l w) = _
    rw [hInner]
  have hQ (v : V) : Continuous (fun k : K => Complex.normSq ⟪π k w, v⟫_ℂ) :=
    Complex.continuous_normSq.comp (hwc.inner continuous_const)
  have hQi (v : V) : Integrable (fun k : K => Complex.normSq ⟪π k w, v⟫_ℂ) μ :=
    (hQ v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hForm (v : V) :
      ⟪v, T v⟫_ℂ = ↑(∫ k, Complex.normSq ⟪π k w, v⟫_ℂ ∂μ) := by
    let L : V →L[ℂ] ℂ := innerSL ℂ v
    change L (T v) = _
    rw [hT, ← L.integral_comp_comm (hInt v)]
    change (∫ k, ⟪v, A k v⟫_ℂ ∂μ) = Complex.ofRealCLM _
    rw [← Complex.ofRealCLM.integral_comp_comm (hQi v)]
    apply integral_congr_ae
    filter_upwards [] with k
    simp only [A, rankOne_apply, inner_smul_right, Complex.ofRealCLM_apply]
    rw [← inner_conj_symm v (π k w), Complex.normSq_eq_conj_mul_self, mul_comm]
  refine ⟨T, (∫ k, A' k ∂μ).property, ?_, hComm, ?_⟩
  · apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    change conj ⟪T v, v⟫_ℂ = ⟪T v, v⟫_ℂ
    calc
      conj ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := inner_conj_symm _ _
      _ = conj ⟪v, T v⟫_ℂ := by rw [hForm]; simp
      _ = ⟪T v, v⟫_ℂ := inner_conj_symm _ _
  · have hpos : 0 < ∫ k, Complex.normSq ⟪π k w, w⟫_ℂ ∂μ := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : K)) (hQ w) (hQi w)
        (fun k => Complex.normSq_nonneg _)
      rw [map_one]
      change Complex.normSq ⟪w, w⟫_ℂ ≠ 0
      simpa only [ne_eq, Complex.normSq_eq_zero, inner_self_eq_zero] using hw
    intro hzero
    have hh := congrArg Complex.re (hForm w)
    simp only [hzero, inner_zero_right, Complex.zero_re, Complex.ofReal_re] at hh
    exact hpos.ne' hh.symm

include μ in
/-- In a continuous unitary action of a compact group, the vectors with finite-dimensional
orbit span are dense. -/
theorem dense_finiteVectors_of_compact_unitary (hc : IsContinuousRepresentation π)
    (hu : ∀ k v, ‖π k v‖ = ‖v‖) :
    Dense {v : V | FiniteVectors.IsFiniteVector
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) v} := by
  let ρ : Representation ℂ K V := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π
  let D := (FiniteVectors.subrepresentation ρ).toSubmodule
  change Dense (D : Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let : CompleteSpace D.topologicalClosure :=
    completeSpace_coe_iff_isComplete.mpr D.isClosed_topologicalClosure.isComplete
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro w hw
  by_contra hw₀
  obtain ⟨T, hT, hs, hComm, hTw⟩ := exists_averageRankOne π μ hc hu hw₀
  apply hTw
  have hEigen (c : ℂ) : T w ∈ (Module.End.eigenspace T.toLinearMap c)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hev : T v = c • v := Module.End.mem_eigenspace_iff.mp hv
    rw [← hs.apply_clm, hev, inner_smul_left]
    by_cases hc₀ : c = 0
    · simp [hc₀]
    · let W : Subrepresentation ρ :=
        { toSubmodule := Module.End.eigenspace T.toLinearMap c
          apply_mem_toSubmodule := fun k y hy => Module.End.mem_eigenspace_iff.mpr (by
            change T (π k y) = c • π k y
            rw [hComm, show T y = c • y from Module.End.mem_eigenspace_iff.mp hy, map_smul]) }
      let : FiniteDimensional ℂ W.toSubmodule := T.finite_dimensional_eigenspace hT c hc₀
      have hvD : v ∈ D := FiniteVectors.isFiniteVector_of_mem ρ W hv
      rw [Submodule.inner_right_of_mem_orthogonal (D.le_topologicalClosure hvD) hw, mul_zero]
  have hy : T w ∈ (⨆ c : ℂ, Module.End.eigenspace T.toLinearMap c)ᗮ := by
    rwa [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  rwa [T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs, Submodule.mem_bot] at hy

include μ in
/-- A continuous topologically irreducible unitary representation of a compact group is
finite-dimensional. -/
theorem finiteDimensional_of_compact_unitary_irreducible (hc : IsContinuousRepresentation π)
    (hu : ∀ k v, ‖π k v‖ = ‖v‖) (hi : IsTopologicallyIrreducible π) :
    FiniteDimensional ℂ V := by
  let := hi.1
  let ρ : Representation ℂ K V := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π
  obtain ⟨v, hv, hv₀⟩ := (dense_finiteVectors_of_compact_unitary π μ hc hu).exists_mem_open
    (U := ({0} : Set V)ᶜ) isClosed_singleton.isOpen_compl (by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv⟩)
  let W := FiniteVectors.orbitSubrepresentation ρ v
  let : FiniteDimensional ℂ W.toSubmodule := hv
  have hW : W.toSubmodule = ⊤ := (hi.2 W.toSubmodule W.toSubmodule.closed_of_finiteDimensional
    (fun k y hy => W.apply_mem_toSubmodule k hy)).resolve_left fun h => by
    have hmem : v ∈ W.toSubmodule := FiniteVectors.self_mem_orbitSpan ρ v
    rw [h] at hmem
    exact hv₀ hmem
  let : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := hW ▸ (inferInstance :
    FiniteDimensional ℂ W.toSubmodule)
  exact .of_injective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.injective

end Langlands.Archimedean
