import Langlands.Global.Factors.CuspidalPairCompletedRightStripNonvanishing
import Langlands.Global.GeneralLinearResidualRankOneSign

/-! # The rank-one residual scalar in the contour strip

The right nonvanishing strip of the completed pair controls the denominator
after a unit shift. The only possible pole of the normalized scalar in this
region is at `1`. For a self-pair the poles at `0` and `1` cancel in the ratio
at `0`.
-/

noncomputable section

set_option autoImplicit false

open scoped Topology

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile HasRightNonvanishingStrip)
open Filter Set

private theorem rankOneNormalizingScalar_order {Λ E : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (s : ℂ) :
    meromorphicOrderAt (rankOneNormalizingScalar Λ E) s =
      meromorphicOrderAt Λ s - meromorphicOrderAt Λ (s + 1) := by
  have hShift : Meromorphic (fun w : ℂ => Λ (w + 1)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hΛ
  have hDen : Meromorphic (fun w : ℂ => Λ (w + 1) * E w) :=
    hShift.fun_mul (fun w => (hE w).1.meromorphicAt)
  unfold rankOneNormalizingScalar
  rw [meromorphicOrderAt_toMeromorphicNFOn (hΛ.fun_div hDen).meromorphicOn (mem_univ s),
    fun_meromorphicOrderAt_div (hΛ s) (hDen s),
    fun_meromorphicOrderAt_mul (hShift s) (hE s).1.meromorphicAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    (hE s).1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hE s).2, add_zero]

private theorem poleProfile_order_eq_neg_one {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hc : cond) {s : ℂ} (hs : s ∈ ({0, 1} : Set ℂ)) :
    meromorphicOrderAt Λ s = -1 := by
  have hlo := (hΛ.2 s hs).2.1
  have hhi := ((hΛ.2 s hs).2.2.mpr hc)
  lift meromorphicOrderAt Λ s to ℤ using hhi.ne_top with n
  have hlo' : (-1 : ℤ) ≤ n := by
    rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl] at hlo
    exact WithTop.coe_le_coe.mp hlo
  have hhi' : n < (0 : ℤ) := by exact_mod_cast hhi
  have hn : n = -1 := by omega
  simp [hn]

private theorem order_sub_nonneg {a b : WithTop ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) : 0 ≤ a - b := by
  have hNeg : 0 ≤ -b := by
    rcases lt_or_eq_of_le hb with h | h
    · exact (LinearOrderedAddCommGroupWithTop.neg_pos.mpr (Or.inl h)).le
    · rw [h, neg_zero]
  rw [sub_eq_add_neg]
  exact ha.trans (le_add_of_nonneg_right hNeg)

private theorem rankOneNormalizingScalar_order_nonneg {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {s : ℂ} (hs : s ≠ 1 ∨ ¬cond) (hDen : meromorphicOrderAt Λ (s + 1) ≤ 0) :
    0 ≤ meromorphicOrderAt (rankOneNormalizingScalar Λ E) s := by
  classical
  rw [rankOneNormalizingScalar_order hΛ.meromorphic hE]
  by_cases hzero : s = 0 ∧ cond
  · obtain ⟨rfl, hc⟩ := hzero
    norm_num [poleProfile_order_eq_neg_one hΛ hc (s := 0) (by simp),
      poleProfile_order_eq_neg_one hΛ hc (s := 1) (by simp)]
  have hNum : 0 ≤ meromorphicOrderAt Λ s := by
    by_cases hmem : s ∈ ({0, 1} : Set ℂ)
    · refine le_of_not_gt fun hneg => ?_
      have hc := (hΛ.2 s hmem).2.2.mp hneg
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with h | h
      · exact hzero ⟨h, hc⟩
      · exact hs.elim (fun hne => hne h) (fun hnc => hnc hc)
    · have hOpen : IsOpen ({0, 1} : Set ℂ)ᶜ :=
        ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
      exact (hΛ.1.analyticAt (hOpen.mem_nhds hmem)).meromorphicOrderAt_nonneg
  exact order_sub_nonneg hNum hDen

/-- In the bounded contour strip the rank-one scalar is holomorphic away from
the possible self-pair pole at `1`. -/
theorem rankOneNormalizingScalar_analyticAt {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {B η : ℝ} (hStrip : HasRightNonvanishingStrip Λ B η)
    {s : ℂ} (hsr : -η < s.re) (hsi : |s.im| ≤ B) (hs : s ≠ 1 ∨ ¬cond) :
    AnalyticAt ℂ (rankOneNormalizingScalar Λ E) s := by
  have hNF : MeromorphicNFAt (rankOneNormalizingScalar Λ E) s :=
    meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ s)
  apply hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  apply rankOneNormalizingScalar_order_nonneg hΛ hE hs
  exact hStrip (s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by simpa only [Complex.add_im, Complex.one_im, add_zero] using hsi)

/-- The reflection `z ↦ 1 - z` carries the order of `D` at `1 - s` to
the order of `z ↦ D (1 - z)` at `s`. -/
private theorem meromorphicOrderAt_comp_one_sub {D : ℂ → ℂ} {s : ℂ}
    (hD : MeromorphicAt D (1 - s)) :
    meromorphicOrderAt (fun z => D (1 - z)) s = meromorphicOrderAt D (1 - s) := by
  have hR : Tendsto (fun z : ℂ => 1 - z) (𝓝[≠] s) (𝓝[≠] (1 - s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z hz h => hz (sub_right_injective h))
  have hDc : MeromorphicAt (fun z => D (1 - z)) s :=
    hD.comp_analyticAt (g := fun z : ℂ => 1 - z) (by fun_prop)
  cases h : meromorphicOrderAt D (1 - s) with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at h ⊢
    exact hR.eventually h
  | coe n =>
    obtain ⟨g, hg, hg0, hgeq⟩ := (meromorphicOrderAt_eq_int_iff (n := n) hD).mp h
    rw [meromorphicOrderAt_eq_int_iff (n := n) hDc]
    refine ⟨fun z => (-1 : ℂ) ^ n * g (1 - z), analyticAt_const.mul
      (hg.comp (f := fun z : ℂ => 1 - z) (by fun_prop)),
      mul_ne_zero (zpow_ne_zero n (by norm_num)) hg0, ?_⟩
    filter_upwards [hR.eventually hgeq] with z hz
    rw [hz, smul_eq_mul, smul_eq_mul, show 1 - z - (1 - s) = (-1 : ℂ) * (z - s) by ring,
      mul_zpow]
    ring

private theorem pair_order_reflect {Λ D E : ℂ → ℂ} (hD : Meromorphic D)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s = E s * D (1 - s)) (s : ℂ) :
    meromorphicOrderAt Λ s = meromorphicOrderAt D (1 - s) := by
  have heq : Λ =ᶠ[𝓝[≠] s] (fun z => E z * D (1 - z)) :=
    hFE.filter_mono (nhdsNE_le_codiscrete s)
  have hDc : MeromorphicAt (fun z => D (1 - z)) s :=
    (hD (1 - s)).comp_analyticAt (g := fun z : ℂ => 1 - z) (by fun_prop)
  rw [meromorphicOrderAt_congr heq, fun_meromorphicOrderAt_mul (hE s).1.meromorphicAt hDc,
    (hE s).1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hE s).2, zero_add,
    meromorphicOrderAt_comp_one_sub (hD (1 - s))]

/-- The reflected strip controls negative differences close to or to the
left of `-1`. The numerator has order zero there, and the denominator has
the order of the reflected pair at `-s`. -/
theorem rankOneNormalizingScalar_leftStrip {Λ D E : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hD : Meromorphic D) (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s = E s * D (1 - s))
    (hRight : ∀ w : ℂ, 1 < w.re → meromorphicOrderAt D w = 0)
    {B η : ℝ} (hStrip : HasRightNonvanishingStrip D B η)
    {s : ℂ} (hsr : s.re < 0) (hsr' : s.re < -1 + η) (hsi : |s.im| ≤ B) :
    AnalyticAt ℂ (rankOneNormalizingScalar Λ E) s ∧
      meromorphicOrderAt (rankOneNormalizingScalar Λ E) s = -meromorphicOrderAt D (-s) := by
  have hRef : meromorphicOrderAt Λ s = 0 :=
    (pair_order_reflect hD hE hFE s).trans
      (hRight (1 - s) (by simp only [Complex.sub_re, Complex.one_re]; linarith))
  have hShift : 1 - (s + 1) = -s := by ring
  have hDen : meromorphicOrderAt Λ (s + 1) ≤ 0 := by
    rw [pair_order_reflect hD hE hFE, hShift]
    exact hStrip (-s) (by simp only [Complex.neg_re]; linarith) (by simpa using hsi)
  have hNF : MeromorphicNFAt (rankOneNormalizingScalar Λ E) s :=
    meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ s)
  refine ⟨hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_, ?_⟩
  · rw [rankOneNormalizingScalar_order hΛ hE, hRef]
    exact order_sub_nonneg le_rfl hDen
  · rw [rankOneNormalizingScalar_order hΛ hE, hRef, pair_order_reflect hD hE hFE,
      hShift, zero_sub]

/-- The rank-one scalar with its possible pole at `1` removed. -/
def clearedRankOneNormalizingScalar (Λ E : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => (s - 1) * rankOneNormalizingScalar Λ E s) univ

private theorem clearedRankOneNormalizingScalar_order {Λ E : ℂ → ℂ} (s : ℂ) :
    meromorphicOrderAt (clearedRankOneNormalizingScalar Λ E) s =
      meromorphicOrderAt (fun z : ℂ => z - 1) s +
        meromorphicOrderAt (rankOneNormalizingScalar Λ E) s := by
  have hR : Meromorphic (rankOneNormalizingScalar Λ E) :=
    meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ univ).meromorphicOn
  have hLin : Meromorphic (fun z : ℂ => z - 1) := fun s =>
    (show AnalyticAt ℂ (fun z : ℂ => z - 1) s by fun_prop).meromorphicAt
  unfold clearedRankOneNormalizingScalar
  rw [meromorphicOrderAt_toMeromorphicNFOn (hLin.fun_mul hR).meromorphicOn (mem_univ s),
    fun_meromorphicOrderAt_mul (hLin s) (hR s)]

/-- Multiplying by the one possible pole equation clears the scalar on the
entire bounded contour strip. At `1` its value is nonzero exactly for a
pair with a pole, provided the denominator is a holomorphic unit at `2`. -/
theorem clearedRankOneNormalizingScalar_spec {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {B η : ℝ} (hStrip : HasRightNonvanishingStrip Λ B η)
    (hTwo : meromorphicOrderAt Λ 2 = 0) {s : ℂ} (hsr : -η < s.re) (hsi : |s.im| ≤ B) :
    AnalyticAt ℂ (clearedRankOneNormalizingScalar Λ E) s ∧
      (s ≠ 1 → clearedRankOneNormalizingScalar Λ E s = (s - 1) * rankOneNormalizingScalar Λ E s) ∧
      (s = 1 → (clearedRankOneNormalizingScalar Λ E s ≠ 0 ↔ cond)) := by
  classical
  by_cases hs : s = 1
  · subst s
    have hNF : MeromorphicNFAt (clearedRankOneNormalizingScalar Λ E) 1 :=
      meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ (1 : ℂ))
    have ho : meromorphicOrderAt (clearedRankOneNormalizingScalar Λ E) 1 =
        1 + meromorphicOrderAt Λ 1 := by
      rw [clearedRankOneNormalizingScalar_order, meromorphicOrderAt_id_sub_const,
        rankOneNormalizingScalar_order hΛ.meromorphic hE]
      have hShift : (1 : ℂ) + 1 = 2 := by norm_num
      rw [hShift, hTwo, sub_zero]
    refine ⟨hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_, by simp, fun _ => ?_⟩
    · rw [ho]
      have hh := add_le_add_right (hΛ.2 1 (by simp)).2.1 (1 : WithTop ℤ)
      have hzero : (1 : WithTop ℤ) + (-1) = 0 := by norm_num
      simpa only [hzero] using hh
    · rw [← hNF.meromorphicOrderAt_eq_zero_iff, ho]
      constructor
      · intro h
        by_contra hc
        have hNonneg : 0 ≤ meromorphicOrderAt Λ 1 :=
          le_of_not_gt fun hneg => hc ((hΛ.2 1 (by simp)).2.2.mp hneg)
        exact ((by norm_num : (0 : WithTop ℤ) < 1).trans_le
          (le_add_of_nonneg_right hNonneg)).ne h.symm
      · intro hc
        norm_num [poleProfile_order_eq_neg_one hΛ hc (s := 1) (by simp)]
  · have hR := rankOneNormalizingScalar_analyticAt hΛ hE hStrip hsr hsi (Or.inl hs)
    have hRaw : AnalyticAt ℂ (fun z : ℂ => (z - 1) * rankOneNormalizingScalar Λ E z) s :=
      (show AnalyticAt ℂ (fun z : ℂ => z - 1) s by fun_prop).fun_mul hR
    have hM : MeromorphicOn (fun z : ℂ => (z - 1) * rankOneNormalizingScalar Λ E z) univ :=
      fun z _ => (show AnalyticAt ℂ (fun w : ℂ => w - 1) z by fun_prop).meromorphicAt.mul
        ((meromorphicNFOn_toMeromorphicNFOn _ univ (mem_univ z) :
          MeromorphicNFAt (rankOneNormalizingScalar Λ E) z).meromorphicAt)
    have hEq : clearedRankOneNormalizingScalar Λ E =ᶠ[𝓝 s]
        (fun z : ℂ => (z - 1) * rankOneNormalizingScalar Λ E z) :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hM (mem_univ s)).trans
        (Filter.EventuallyEq.of_eq (toMeromorphicNFAt_eq_self.mpr hRaw.meromorphicNFAt))
    exact ⟨hRaw.congr hEq.symm, fun _ => hEq.eq_of_nhds, fun h => (hs h).elim⟩

end Langlands.Global.GeneralLinearResidual
