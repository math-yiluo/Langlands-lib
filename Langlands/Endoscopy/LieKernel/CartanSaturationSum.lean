import Langlands.Endoscopy.LieKernel.CartanSaturationRank
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summing the scaled volumes on an initial annulus -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open Weighted LieAlgebra Module Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal Function

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L]
  [MeasurableSpace L] [BorelSpace L]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- The Jacobian at step `n` of a contraction with determinant exponent `J`. -/
def jac (a : F) (J n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (absF (a ^ n) ^ J)

/-- Simultaneous control of the sum over all inverse parameter dilations. -/
def SummedBound (T : Submodule F L) (μ : Measure L) (ν : Measure T)
    (a : F) (J : ℕ) (K : Set L) : Prop :=
  ∃ C : ℝ≥0, ∀ (B : Set T) (δ : ℝ), Regular T B δ →
    (∑' n : ℕ, jac a J n * μ (K ∩ sat F (T.subtype '' scaled (a ^ n)⁻¹ B))) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B

variable {T : Submodule F L} {μ : Measure L} {ν : Measure T} {a : F} {J : ℕ}

omit [FiniteDimensional F L] [IsModuleTopology F L] [BorelSpace L] in
lemma summedBound_of_compact {K : Set L} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, SummedBound T μ ν a J U) : SummedBound T μ ν a J K := by
  refine hK.induction_on (p := SummedBound T μ ν a J) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro K K' hs ⟨C, hC⟩
    refine ⟨C, fun B δ hB => le_trans (ENNReal.tsum_le_tsum fun n =>
      mul_le_mul_right (measure_mono (inter_subset_inter hs (Subset.refl _))) _) (hC B δ hB)⟩
  · rintro U V ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun B δ hB => ?_⟩
    rw [ENNReal.coe_add, add_mul, add_mul]
    refine le_trans ?_ (add_le_add (hC B δ hB) (hD B δ hB))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [union_inter_distrib_right, ← mul_add]
    exact mul_le_mul_right (measure_union_le _ _) _
  · intro x hx
    obtain ⟨U, hU, hsum⟩ := h x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hsum⟩

private lemma jac_cancel (ha : a ≠ 0) (d t k n : ℕ) (ht : t ≤ d) :
    jac a (d + t + k) n *
      (ENNReal.ofReal (absF ((a ^ n)⁻¹) ^ (d - t)) * ENNReal.ofReal (absF ((a ^ n)⁻¹)) ^ (2*t)) =
    ENNReal.ofReal (absF a ^ k) ^ n := by
  unfold jac
  rw [← ENNReal.ofReal_pow ((absF).nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg ((absF).nonneg _) _),
    ← ENNReal.ofReal_mul (pow_nonneg ((absF).nonneg _) _),
    ← ENNReal.ofReal_pow (pow_nonneg ((absF).nonneg _) _), ← pow_add, map_inv₀,
    show d - t + 2*t = d + t by omega, pow_add, inv_pow, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ ((absF).pos (pow_ne_zero _ ha)).ne'), one_mul,
    map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n k]

variable [ν.IsAddHaarMeasure]

private lemma single_scale_bound {K : Set L} {C : ℝ≥0}
    (hC : ∀ (B : Set T) (δ : ℝ), Regular T B δ →
      μ (K ∩ sat F (T.subtype '' B)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B)
    (ha : a ≠ 0) (k n : ℕ) {B : Set T} {δ : ℝ} (hB : Regular T B δ) :
    jac a (finrank F L + finrank F T + k) n *
      μ (K ∩ sat F (T.subtype '' scaled (a ^ n)⁻¹ B)) ≤
    ENNReal.ofReal (absF a ^ k) ^ n * ((C : ℝ≥0∞) * ENNReal.ofReal δ * ν B) := by
  have hn := inv_ne_zero (pow_ne_zero n ha)
  refine le_trans (mul_le_mul_right (hC _ _ (hB.scaled hn)) _) ?_
  rw [volume_scaled ν hn, ENNReal.ofReal_mul (pow_nonneg ((absF).nonneg _) _),
    ← jac_cancel ha _ _ k n T.finrank_le]
  exact le_of_eq (by ac_rfl)

lemma summedBound_of_subcritical {K : Set L} (h : Bound T μ ν K)
    (ha : a ≠ 0) (hlt : absF a < 1) {k : ℕ} (hk : 0 < k) :
    SummedBound T μ ν a (finrank F L + finrank F T + k) K := by
  obtain ⟨C, hC⟩ := h
  let r := ENNReal.ofReal (absF a ^ k)
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr (pow_lt_one₀ ((absF).nonneg _) hlt hk.ne')
  have hf : (∑' n : ℕ, r ^ n) ≠ ⊤ := (tsum_geometric_lt_top.mpr hr).ne
  refine ⟨(∑' n : ℕ, r ^ n).toNNReal * C, fun B δ hB => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun n => single_scale_bound hC ha k n hB) ?_
  rw [ENNReal.tsum_mul_right, ENNReal.coe_mul, ENNReal.coe_toNNReal hf]
  exact le_of_eq (by simp only [r, mul_assoc])

/-- A positive absolute value of one nonleading characteristic coefficient
is a locally constant homogeneous invariant of strictly positive degree. -/
def level (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (i : ℕ) (x : L) : ℝ :=
  LocalField.residueNormalizedAbsoluteValue F ((ad F L x).charpoly.coeff i)

omit [MeasurableSpace L] [BorelSpace L] in
lemma isOpen_level (i : ℕ) {c : ℝ} (hc : 0 < c) : IsOpen {x : L | level F i x = c} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change level F i x = c at hx
  have hn : (ad F L x).charpoly.coeff i ≠ 0 := by
    intro h
    rw [← hx, level, h, map_zero] at hc
    exact lt_irrefl _ hc
  filter_upwards [(CartanCompact.continuous_charpoly_coeff F i).continuousAt.eventually
    (Unramified.eventually_residueNormalizedAbsoluteValue_eq hn)] with y hy
  exact hy.trans hx

omit [TopologicalSpace L] [IsModuleTopology F L] [MeasurableSpace L] [BorelSpace L] in
private lemma restrict_level {K : Set L} {i : ℕ} {c : ℝ} (hK : ∀ x ∈ K, level F i x = c)
    (ha : a ≠ 0) (B : Set T) (n : ℕ) :
    K ∩ sat F (T.subtype '' scaled (a ^ n)⁻¹ B) ⊆
      K ∩ sat F (T.subtype '' scaled (a ^ n)⁻¹
        (B ∩ {y : T | level F i y.val = c * (absF a ^ (2 * (finrank F L - i))) ^ n})) := by
  rintro x ⟨hx, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, g, hg, hgy⟩
  have hval : level F i (((a ^ n)⁻¹) ^ 2 • y.val) = c := by
    rw [← hK x hx, ← hgy]
    change level F i _ = level F i (g (((a ^ n)⁻¹) ^ 2 • y.val))
    rw [level, level, CartanCompact.charpoly_ad_lieEquiv F]
  refine ⟨hx, _, ⟨_, ⟨y, ⟨hy, ?_⟩, rfl⟩, rfl⟩, g, hg, hgy⟩
  have hback : (a ^ n) ^ 2 • (((a ^ n)⁻¹) ^ 2 • y.val) = y.val := by
    rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ha)), one_smul]
  calc
    level F i y.val = level F i ((a ^ n) ^ 2 • (((a ^ n)⁻¹) ^ 2 • y.val)) := by rw [hback]
    _ = c * (absF a ^ (2 * (finrank F L - i))) ^ n := by
      rw [← hval, level, level, coeff_ad_smul _ (pow_ne_zero _ (pow_ne_zero _ ha)),
        map_mul, map_pow, map_pow, map_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2
      ring

lemma summedBound_of_level {K : Set L} (h : Bound T μ ν K)
    (ha : a ≠ 0) (hlt : absF a < 1) {i : ℕ} (hi : i < finrank F L) {c : ℝ}
    (hc : 0 < c) (hK : ∀ x ∈ K, level F i x = c) :
    SummedBound T μ ν a (finrank F L + finrank F T) K := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun B δ hB => ?_⟩
  let r := absF a ^ (2 * (finrank F L - i))
  have hr : 0 < r := pow_pos ((absF).pos ha) _
  have hr' : r < 1 := pow_lt_one₀ ((absF).nonneg _) hlt (by omega)
  let P (n : ℕ) := B ∩ {y : T | level F i y.val = c * r ^ n}
  have hP (n : ℕ) : Regular T (P n) δ :=
    ⟨hB.1.inter ((isOpen_level i (mul_pos hc (pow_pos hr n))).preimage continuous_subtype_val),
      hB.2.1, fun y hy => hB.2.2 y hy.1⟩
  have hd : Pairwise (Disjoint on P) := by
    intro n m hnm
    refine disjoint_left.mpr fun y hn hm => hnm ?_
    exact (pow_right_strictAnti₀ hr hr').injective
      (mul_left_cancel₀ hc.ne' (hn.2.symm.trans hm.2))
  refine le_trans (b := ∑' n : ℕ, (C : ℝ≥0∞) * ENNReal.ofReal δ * ν (P n)) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro n
    refine le_trans (mul_le_mul_right (measure_mono (restrict_level hK ha B n)) _) ?_
    simpa only [Nat.add_zero, pow_zero, ENNReal.ofReal_one, one_pow, one_mul] using
      single_scale_bound hC ha 0 n (hP n)
  · rw [ENNReal.tsum_mul_left, ← measure_iUnion hd (fun n => (hP n).1.measurableSet)]
    exact mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_left)) _

lemma summedBound_of_annulus {K : Set L} (hK : IsCompact K) (ha : a ≠ 0)
    (hlt : absF a < 1) {r : ℕ} (hr : r ≤ finrank F L - finrank F T)
    (hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, Bound T μ ν U)
    (hjump : ∀ z ∈ K, IsNilpotent (ad F L z) → r < finrank F (ad F L z).range) :
    SummedBound T μ ν a (2 * finrank F L - r) K := by
  have ht := T.finrank_le
  refine summedBound_of_compact hK fun z hz => ?_
  obtain ⟨U, hU, h⟩ := hloc z hz
  rcases hr.eq_or_lt with he | hl
  · rw [show 2 * finrank F L - r = finrank F L + finrank F T by omega]
    by_cases hn : IsNilpotent (ad F L z)
    · let S := {y : L | finrank F (ad F L z).range ≤ finrank F (ad F L y).range}
      refine ⟨S, eventually_rank_ge F z, 0, ?_⟩
      intro B δ hB
      have hnone (n : ℕ) : S ∩ sat F (T.subtype '' scaled (a ^ n)⁻¹ B) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have hx' : finrank F (ad F L z).range ≤ finrank F (ad F L x).range := hx.1
        rw [rank_sat (hB.scaled (inv_ne_zero (pow_ne_zero n ha))) hx.2, ← he] at hx'
        exact (hjump z hz hn).not_ge hx'
      simp only [hnone, measure_empty, mul_zero, tsum_zero]
      exact bot_le
    · obtain ⟨i, hi, hne⟩ := exists_coeff_ne_zero hn
      have hc : 0 < level F i z := (absF).pos hne
      let V := {x : L | level F i x = level F i z}
      have hv : V ∈ 𝓝 z := (isOpen_level (F := F) (L := L) i hc).mem_nhds rfl
      have h' : Bound T μ ν (U ∩ V) := by
        obtain ⟨C, hC⟩ := h
        exact ⟨C, fun B δ hB =>
          (measure_mono (inter_subset_inter inter_subset_left (Subset.refl _))).trans (hC B δ hB)⟩
      exact ⟨U ∩ V, inter_mem hU hv, summedBound_of_level h' ha hlt hi hc fun _ hx => hx.2⟩
  · rw [show 2 * finrank F L - r =
        finrank F L + finrank F T + (finrank F L - finrank F T - r) by omega]
    exact ⟨U, hU, summedBound_of_subcritical h ha hlt (Nat.sub_pos_of_lt hl)⟩

end Langlands.Endoscopy.LieKernel.CartanSaturation
