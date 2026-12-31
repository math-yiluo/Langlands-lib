import Langlands.Stabilization.Global.HeckeNonzero
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-! # Detecting a nonzero test operator by separation at the identity -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Global

universe z

namespace HeckeNonzero

variable {H : Type} [Group H] [TopologicalSpace H]

private def multipliers (Q : Submodule ℂ (H → ℂ)) : Subalgebra ℝ (H → ℝ) where
  carrier := {u | Continuous u ∧ ∀ f ∈ Q, (fun g => u g • f g) ∈ Q}
  algebraMap_mem' r := ⟨continuous_const, fun f hf => (Q.restrictScalars ℝ).smul_mem r hf⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨ha.add hb, fun f hf => ?_⟩
    simpa only [Pi.add_apply, add_smul, Pi.add_def] using Q.add_mem (ha' f hf) (hb' f hf)
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨ha.mul hb, fun f hf => ?_⟩
    simpa only [Pi.mul_apply, mul_smul] using ha' _ (hb' f hf)

private theorem separating_sum (Q : Submodule ℂ (H → ℂ))
    (hs : ∀ x : H, x ≠ 1 → ∃ u ∈ multipliers Q, u x ≠ u 1)
    {K : Set H} (hK : IsCompact K) (he : 1 ∉ K) :
    ∃ t ∈ multipliers Q, t 1 = 0 ∧ ∀ x ∈ K, 1 < t x := by
  let A := multipliers Q
  have sep (x : K) : ∃ u ∈ A, u 1 = 0 ∧ 1 < u x ^ 2 := by
    obtain ⟨u,hu,hx⟩ := hs x.val (fun h => he (h ▸ x.property))
    let c := 2 / (u x - u 1)
    refine ⟨c • (u - algebraMap ℝ (H → ℝ) (u 1)),
      A.smul_mem (A.sub_mem hu (A.algebraMap_mem _)) c, ?_, ?_⟩
    · change c * (u 1 - u 1) = 0
      rw [sub_self, mul_zero]
    · change 1 < (2 / (u x - u 1) * (u x - u 1)) ^ 2
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      norm_num
  choose u hu hz hp using sep
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : K => {g : H | 1 < u x g ^ 2})
    (fun x => isOpen_lt continuous_const ((hu x).1.pow 2))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hp ⟨x,hx⟩⟩)
  refine ⟨∑ i ∈ s, u i ^ 2, A.sum_mem (fun i _ => A.pow_mem (hu i) 2), ?_, ?_⟩
  · simp [Finset.sum_apply, hz]
  intro x hx
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp (hs hx)
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact lt_of_lt_of_le (show 1 < u i x ^ 2 from h)
    (Finset.single_le_sum (f := fun j => u j x ^ 2) (fun _ _ => sq_nonneg _) hi)

private theorem peak (Q : Submodule ℂ (H → ℂ))
    (hs : ∀ x : H, x ≠ 1 → ∃ u ∈ multipliers Q, u x ≠ u 1)
    (w : H → ℝ) (hw : Continuous w) (hk : HasCompactSupport w) (he : 0 < w 1) :
    ∃ b ∈ multipliers Q, 1 < b 1 ∧ (∀ x, w x ≠ 0 → 0 ≤ b x) ∧ (∀ x, w x < 0 → b x ≤ 1) := by
  have hK : IsCompact (tsupport w) := hk
  obtain ⟨t,ht,ht1,ht'⟩ := separating_sum Q hs (hK.inter_right (isClosed_le hw continuous_const))
    (fun h => he.not_ge h.2)
  obtain ⟨L,hL⟩ := (hK.image ht.1).bddAbove
  let c := 1 + |L|
  have hc : 0 < c := by unfold c; positivity
  let b : H → ℝ := fun g => 1 + (1 - t g) / c
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · have hb : b = 1 + c⁻¹ • ((1 : H → ℝ) - t) := by
      funext g
      simp [b, div_eq_mul_inv, mul_comm]
    rw [hb]
    exact (multipliers Q).add_mem (one_mem _) ((multipliers Q).smul_mem
      ((multipliers Q).sub_mem (one_mem _) ht) _)
  · simp only [b, ht1, sub_zero, lt_add_iff_pos_right]
    exact one_div_pos.mpr hc
  · intro x hx
    have hl : t x ≤ L := hL ⟨x, subset_tsupport _ hx, rfl⟩
    have hlow : -1 ≤ (1 - t x) / c := by
      rw [le_div_iff₀ hc]
      unfold c
      linarith [le_abs_self L]
    unfold b
    linarith
  · intro x hx
    have hl := ht' x ⟨subset_tsupport _ hx.ne, hx.le⟩
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) hc.le)

private theorem pointwise (b w : ℝ) (hp : w ≠ 0 → 0 ≤ b) (hm : w < 0 → b ≤ 1) (n : ℕ) :
    n * (max (b - 1) 0 * w) - |w| ≤ b ^ n * w := by
  by_cases h : 1 < b
  · have hw : 0 ≤ w := le_of_not_gt fun hw => h.not_ge (hm hw)
    rw [max_eq_left (sub_nonneg.mpr h.le), abs_of_nonneg hw, ← mul_assoc]
    have ht := one_add_mul_le_pow (show -2 ≤ b - 1 by linarith) n
    rw [add_sub_cancel] at ht
    nlinarith [mul_le_mul_of_nonneg_right ht hw]
  · have hb := le_of_not_gt h
    rw [max_eq_right (sub_nonpos.mpr hb), zero_mul, mul_zero, zero_sub]
    rcases lt_trichotomy w 0 with hw | hw | hw
    · rw [abs_of_neg hw, neg_neg]
      exact le_mul_of_le_one_left hw.le (pow_le_one₀ (hp hw.ne) hb)
    · simp [hw]
    · exact le_trans (neg_nonpos.mpr (abs_nonneg _))
        (mul_nonneg (pow_nonneg (hp hw.ne') _) hw.le)

private theorem positive [MeasurableSpace H] [BorelSpace H] (m : Measure H)
    [IsFiniteMeasureOnCompacts m] [Measure.IsOpenPosMeasure m]
    (w : H → ℝ) (hw : Continuous w) (hk : HasCompactSupport w) (he : 0 < w 1)
    (b : H → ℝ) (hb : Continuous b) (hb1 : 1 < b 1)
    (hp : ∀ x, w x ≠ 0 → 0 ≤ b x) (hm : ∀ x, w x < 0 → b x ≤ 1) :
    ∃ n : ℕ, 0 < ∫ x, b x ^ n * w x ∂m := by
  let u (x : H) := max (b x - 1) 0 * w x
  have hu : Continuous u := ((hb.sub continuous_const).max continuous_const).mul hw
  have hku : HasCompactSupport u := HasCompactSupport.mul_left
    (f := fun x => max (b x - 1) 0) hk
  have hnu : 0 ≤ u := by
    intro x
    change 0 ≤ max (b x - 1) 0 * w x
    by_cases h : w x < 0
    · rw [max_eq_right (sub_nonpos.mpr (hm x h)), zero_mul]
    exact mul_nonneg (le_max_right _ _) (le_of_not_gt h)
  have hu1 : u 1 ≠ 0 := (mul_pos (lt_max_of_lt_left (sub_pos.mpr hb1)) he).ne'
  have hpos : 0 < ∫ x, u x ∂m := hu.integral_pos_of_hasCompactSupport_nonneg_nonzero hku hnu hu1
  obtain ⟨n,hn⟩ := exists_nat_gt ((∫ x, |w x| ∂m) / (∫ x, u x ∂m))
  have hi := hu.integrable_of_hasCompactSupport («μ» := m) hku
  have hi' := hw.abs.integrable_of_hasCompactSupport («μ» := m) hk.abs
  have hd : Integrable (fun x => b x ^ n * w x) m :=
    ((hb.pow n).mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun x => b x ^ n) hk)
  refine ⟨n, lt_of_lt_of_le ?_ (integral_mono (((hi.const_mul (n : ℝ)).sub hi')) hd
    (fun x => pointwise (b x) (w x) (hp x) (hm x) n))⟩
  change 0 < ∫ x, (n : ℝ) * u x - |w x| ∂m
  rw [integral_sub (hi.const_mul (n : ℝ)) hi', integral_const_mul]
  exact sub_pos.mpr ((div_lt_iff₀ hpos).mp hn)

private theorem nonzero [T2Space H] {Q : Submodule ℂ (H → ℂ)} {M : HaarData H}
    (R : TestAction.{z} M Q) (hs : ∀ x : H, x ≠ 1 → ∃ u ∈ multipliers Q, u x ≠ u 1)
    (p : Q) (hp : Continuous p.val) (hk : HasCompactSupport p.val) (he : p.val 1 = 1)
    [Nontrivial R.V] : ∃ f, R.act f ≠ 0 := by
  let := M.measurable
  let := M.borel
  let := M.haar
  let := InnerProductSpace.rclikeToReal ℂ R.V
  obtain ⟨v,hv⟩ := exists_ne (0 : R.V)
  let w (x : H) := inner ℝ v (p.val x • R.π x v)
  have ho : Continuous (fun x => R.π x v) :=
    R.continuous.comp (continuous_id.prodMk continuous_const)
  have hw : Continuous w := continuous_const.inner (hp.smul ho)
  have he' : 0 < w 1 := by
    simp only [w, he, one_smul, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hk' : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport p.val) from hk)
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by simp [w, h])
  obtain ⟨b,hb,hb1,hbp,hbm⟩ := peak Q hs w hw hk' he'
  obtain ⟨n,hn⟩ := positive M.vol w hw hk' he' b hb.1 hb1 hbp hbm
  let f : Q := ⟨_, ((multipliers Q).pow_mem hb n).2 p.val p.property⟩
  have eq : (∫ x, b x ^ n * w x ∂M.vol) = inner ℝ v (R.act f v) := by
    rw [R.integrated, ← integral_inner (R.integrable f v) v]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change b x ^ n * inner ℝ v (p.val x • R.π x v) =
      inner ℝ v ((b x ^ n • p.val x) • R.π x v)
    rw [smul_assoc, real_inner_smul_right]
  refine ⟨f, fun h => ?_⟩
  rw [eq, h, zero_apply, inner_zero_right] at hn
  exact (lt_irrefl _ hn)

end HeckeNonzero

open HeckeNonzero

theorem heckeNonzero : HeckeNonzeroStatement.{z} := by
  intro F _ _ G _ D σ S P M R hz hs hnt
  obtain ⟨p,hp⟩ := P.unit
  have h1 : p.val 1 = 1 := by
    rw [hp 1 (Subgroup.one_mem _)]
    have ho : ∃ z, D.OutsideShift P.K (finitePlacesIn S) 1 z := by
      refine ⟨1, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro q _
        simp
    rw [HeckeData.outsideValue, dite_eq_left ho]
    have hz' : ho.choose = 1 := Subtype.ext (Subgroup.mem_bot.mp (hz.le ho.choose.property))
    simp [hz']
  refine nonzero R ?_ p p.property.1.1.1 ?_ h1
  · intro x hx
    obtain ⟨u,hu,hx,hm⟩ := hs x hx
    exact ⟨u, ⟨hu,hm⟩, hx⟩
  obtain ⟨C,hC,hp'⟩ := p.property.1.2.1
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro x hx
  obtain ⟨y,hy,z,rfl⟩ := hp' x hx
  have he : z.val = 1 := Subgroup.mem_bot.mp (hz.le z.property)
  rwa [he, mul_one]

end Langlands.Stabilization.Global
