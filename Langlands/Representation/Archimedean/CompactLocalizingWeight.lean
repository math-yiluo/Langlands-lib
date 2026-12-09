import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity

/-! # Finite translation weights concentrated at a compact group's identity -/

open Function Langlands.CompactRepresentativeWeights Langlands.FiniteVectors MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

local notation "L₂" => Lp ℂ 2 ν
local notation "R" => compactLeftRegularL2 ν
local notation "σ" =>
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R : Representation ℂ K L₂)

omit [CompactSpace K] [T2Space K] [IsProbabilityMeasure ν] in
private theorem compactLeftRegularL2_inner (k : K) (v w : L₂) :
    ⟪R k v, R k w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y ↦ k⁻¹ * y) (measurePreserving_mul_left ν k⁻¹)).inner_map_map v w

omit [CompactSpace K] [T2Space K] [IsProbabilityMeasure ν] in
private theorem compactLeftRegularL2_norm (k : K) (v : L₂) : ‖R k v‖ = ‖v‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y ↦ k⁻¹ * y) (measurePreserving_mul_left ν k⁻¹)).norm_map v

omit [T2Space K] [IsProbabilityMeasure ν] in
private theorem continuous_compactLeftRegularL2_orbit (v : L₂) :
    Continuous fun k : K ↦ R k v :=
  (isContinuousRepresentation_compactLeftRegularL2 ν).comp (continuous_id.prodMk continuous_const)

/-- The squared displacement of a vector under compact left translation, as
a continuous complex-valued weight. -/
noncomputable def compactOrbitDisplacementWeight (v : L₂) : C(K, ℂ) :=
  ⟨fun k ↦ (‖R k v - v‖ ^ 2 : ℝ),
    Complex.continuous_ofReal.comp (((continuous_compactLeftRegularL2_orbit ν v).sub
      continuous_const).norm.pow 2)⟩

omit [T2Space K] [IsProbabilityMeasure ν] in
theorem compactOrbitDisplacementWeight_mem_finiteWeights (v : L₂) (hv : IsFiniteVector σ v) :
    compactOrbitDisplacementWeight ν v ∈ finiteWeights (K := K) := by
  let l := innerSL ℂ v
  let T : Representation.IntertwiningMap σ leftRegular :=
    { toLinearMap :=
        { toFun := fun w ↦ ⟨fun k ↦ l (R k⁻¹ w),
            l.continuous.comp ((continuous_compactLeftRegularL2_orbit ν w).comp continuous_inv)⟩
          map_add' := by intro x y; ext k; simp
          map_smul' := by intro c x; ext k; simp }
      isIntertwining' := fun k ↦ by
        ext x a
        change l (R a⁻¹ (R k x)) = l (R ((k⁻¹ * a)⁻¹) x)
        rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp] }
  have hTv : T v ∈ finiteWeights (K := K) := (mem_finiteWeights _).mpr (hv.map T)
  let c : C(K, ℂ) := ContinuousMap.const K ((2 : ℂ) * (‖v‖ : ℂ) ^ 2)
  have hc : c ∈ finiteWeights (K := K) := (finiteWeights (K := K)).algebraMap_mem _
  have he : compactOrbitDisplacementWeight ν v = c - T v - star (T v) := by
    ext k
    have hcross : l (R k⁻¹ v) = ⟪R k v, v⟫_ℂ := by
      change ⟪v, R k⁻¹ v⟫_ℂ = _
      rw [← compactLeftRegularL2_inner ν k, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, one_apply_eq_self]
    change (↑(‖R k v - v‖ ^ 2) : ℂ) = 2 * (‖v‖ : ℂ) ^ 2 - l (R k⁻¹ v) - conj (l (R k⁻¹ v))
    have hself : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    have hconj : conj ⟪R k v, v⟫_ℂ = ⟪v, R k v⟫_ℂ := inner_conj_symm _ _
    calc
      (↑(‖R k v - v‖ ^ 2) : ℂ) = ⟪R k v - v, R k v - v⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (R k v - v)).symm
      _ = _ := by
        rw [inner_sub_sub_self (𝕜 := ℂ), compactLeftRegularL2_inner, hcross, hconj, hself]
        ring
  rw [he]
  exact (finiteWeights (K := K)).sub_mem ((finiteWeights (K := K)).sub_mem hc hTv)
    ((finiteWeights (K := K)).star_mem' hTv)

omit [CompactSpace K] [T2Space K] [IsProbabilityMeasure ν] in
private theorem norm_compactOrbitDisplacement_pow_le (k : K) (n : ℕ) (v : L₂) :
    ‖R (k ^ n) v - v‖ ≤ (n : ℝ) * ‖R k v - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    calc
      ‖R k (R (k ^ n) v) - v‖ =
          ‖R k (R (k ^ n) v - v) + (R k v - v)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖R k (R (k ^ n) v - v)‖ + ‖R k v - v‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖R k v - v‖ + ‖R k v - v‖ := by
        rw [compactLeftRegularL2_norm]
        exact add_le_add ih le_rfl

set_option maxHeartbeats 650000 in
include ν in
/-- There is a real finite translation weight with values in `[0,1]`,
equal to one at the identity and bounded away from one outside a prescribed
open identity neighborhood. Its gap from one grows at most quadratically
under taking powers. -/
theorem exists_localizingWeight_of_open_nhds_one {U : Set K} (hU : IsOpen U) (h1 : (1 : K) ∈ U) :
    ∃ w : C(K, ℂ), w ∈ finiteWeights (K := K) ∧ w 1 = 1 ∧
      (∀ k, w k = ((w k).re : ℂ) ∧ 0 ≤ (w k).re ∧ (w k).re ≤ 1) ∧
      (∀ (k : K) (n : ℕ), 1 - (w (k ^ n)).re ≤ (n : ℝ) ^ 2 * (1 - (w k).re)) ∧
      ∃ δ > 0, ∀ k ∉ U, δ ≤ 1 - (w k).re := by
  classical
  let V := {v : L₂ // IsFiniteVector σ v}
  let O (v : V) := {k : K | 0 < ‖R k v.val - v.val‖}
  have hOo (v : V) : IsOpen (O v) :=
    isOpen_lt continuous_const
      ((continuous_compactLeftRegularL2_orbit ν v.val).sub continuous_const).norm
  have hcover : Uᶜ ⊆ ⋃ v, O v := by
    intro k hk
    have hne : k⁻¹ ≠ 1 := fun h ↦ hk ((inv_eq_one.mp h) ▸ h1)
    obtain ⟨v, hv, hnv⟩ := exists_finiteVector_compactLeftRegularL2_of_ne ν hne
    have hn : R k v ≠ v := by simpa only [inv_inv, inv_one, map_one, one_apply_eq_self] using hnv
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, norm_pos_iff.mpr (sub_ne_zero.mpr hn)⟩
  have hC : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover O hOo hcover
  let D (k : K) := ∑ v ∈ s, ‖R k v.val - v.val‖ ^ 2
  let B : ℝ := 1 + 4 * ∑ v ∈ s, ‖v.val‖ ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  let w : C(K, ℂ) := 1 - (↑B⁻¹ : ℂ) • ∑ v ∈ s, compactOrbitDisplacementWeight ν v.val
  have hw (k : K) : w k = ((1 - D k / B : ℝ) : ℂ) := by
    simp only [w, D, ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, compactOrbitDisplacementWeight, ContinuousMap.coe_mk, smul_eq_mul]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  have hre (k : K) : (w k).re = 1 - D k / B := by rw [hw, Complex.ofReal_re]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : (∑ v ∈ s, compactOrbitDisplacementWeight ν v.val) ∈ finiteWeights (K := K) :=
      (finiteWeights (K := K)).sum_mem fun v _ ↦
        compactOrbitDisplacementWeight_mem_finiteWeights ν v.val v.property
    exact (finiteWeights (K := K)).sub_mem (finiteWeights (K := K)).one_mem
      ((finiteWeights (K := K)).smul_mem hsum _)
  · rw [hw]
    simp [D]
  · intro k
    have hD₀ : 0 ≤ D k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD₁ : D k ≤ B := calc
      D k ≤ ∑ v ∈ s, 4 * ‖v.val‖ ^ 2 := Finset.sum_le_sum fun v _ ↦ by
        have hnorm := (norm_sub_le (R k v.val) v.val)
        rw [compactLeftRegularL2_norm, ← two_mul] at hnorm
        calc
          ‖R k v.val - v.val‖ ^ 2 ≤ (2 * ‖v.val‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 4 * ‖v.val‖ ^ 2 := by ring
      _ ≤ B := by rw [← Finset.mul_sum]; dsimp [B]; linarith
    refine ⟨(hw k).trans (congrArg Complex.ofReal (hre k).symm), ?_, ?_⟩
    · rw [hre, sub_nonneg]
      exact (div_le_one hB).mpr hD₁
    · rw [hre]
      exact sub_le_self _ (div_nonneg hD₀ hB.le)
  · intro k n
    simp only [hre, sub_sub_cancel]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hB.le
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_compactOrbitDisplacement_pow_le ν k n v.val) 2
  · have hpos (k : K) (hk : k ∈ Uᶜ) : 0 < 1 - (w k).re := by
      obtain ⟨v, hvs⟩ := mem_iUnion.mp (hs hk)
      obtain ⟨hv, hvk⟩ := mem_iUnion.mp hvs
      rw [hre, sub_sub_cancel]
      apply div_pos _ hB
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v, hv, pow_pos hvk 2⟩
    by_cases hne : (Uᶜ : Set K).Nonempty
    · obtain ⟨k, hk, hmin⟩ := hC.exists_isMinOn hne
        ((continuous_const.sub (Complex.continuous_re.comp w.continuous)).continuousOn)
      exact ⟨_, hpos k hk, fun y hy ↦ hmin hy⟩
    · exact ⟨1, zero_lt_one, fun k hk ↦ (hne ⟨k, hk⟩).elim⟩

end Langlands.Archimedean
