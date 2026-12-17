import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers
import Langlands.Global.ArchimedeanCompact

/-! # Radial tests supported near the infinite compact subgroup -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global RealReductive ComplexPlace
open _root_.MeasureTheory _root_.MeasureTheory.Measure Finset
open scoped Classical Matrix.Norms.Operator

section MatrixHeight
open _root_.Matrix
variable {r n : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ

theorem radialHeight_one (r n : ℕ) : radialHeight n (1 : Matrix (Fin r) (Fin r) ℂ) = 2 * (r : ℝ) := by
  simp [radialHeight, gramMoment, rowGram, two_mul]

/-- Only unitary matrices can attain height at most twice the rank. -/
theorem unitary_of_radialHeight_le (hn : 0 < n) {T : M} (ht : IsUnit T)
    (hle : radialHeight n T ≤ 2 * (r : ℝ)) : T ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  rw [h.radialHeight_eq n hx, ← sum_add_distrib] at hle
  have hmin (i : Fin r) : 2 ≤ (x i)^n + (x i)⁻¹^n := by
    rw [inv_pow]
    have hp := pow_pos (hx i) n
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul, inv_mul_cancel₀ hp.ne']
    nlinarith [sq_nonneg (x i ^ n - 1)]
  have he (i : Fin r) : x i = 1 := by
    by_contra hn1
    have hne : (x i)^n ≠ 1 := fun heq => hn1
      ((pow_left_inj₀ (hx i).le zero_le_one hn.ne').mp (heq.trans (one_pow n).symm))
    have hi : 2 < (x i)^n + (x i)⁻¹^n := by
      rw [inv_pow]
      have hp := pow_pos (hx i) n
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [add_mul, inv_mul_cancel₀ hp.ne']
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    apply hle.not_gt
    calc
      2 * (r : ℝ) = ∑ _i : Fin r, (2 : ℝ) := by simp [mul_comm]
      _ < _ := sum_lt_sum (fun j _ => hmin j) ⟨i, mem_univ i, hi⟩
  obtain ⟨U,hU⟩ := h
  apply transpose_mem_unitaryGroup_iff.mp
  apply Matrix.mem_unitaryGroup_iff.mpr
  change rowGram T = 1
  rw [hU]
  simpa [he] using (show U.val * U.valᴴ = 1 from U.property.2)
end MatrixHeight

private theorem exists_uniform_cutoff {X ι : Type*} [TopologicalSpace X] (h : ι → X → ℝ)
    (hc : ∀ i, Continuous (h i)) {b : ℝ} {U : Set X} (ho : IsOpen U)
    (hm : ∀ x, (∀ i, h i x ≤ b) → x ∈ U) {D : Set X} (hd : IsCompact D) :
    ∃ a > b, ∀ x ∈ D, (∀ i, h i x < a) → x ∈ U := by
  refine hd.induction_on (p := fun S => ∃ a > b, ∀ x ∈ S, (∀ i, h i x < a) → x ∈ U)
    ⟨b+1,lt_add_one _,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨a,ha,ht⟩
    exact ⟨a,ha,fun x hx => ht x (hst hx)⟩
  · rintro s t ⟨a,ha,hs⟩ ⟨c,hc',ht⟩
    refine ⟨min a c, lt_min ha hc', fun x hx hx' => ?_⟩
    rcases hx with hxs | hxt
    · exact hs x hxs fun i => (lt_min_iff.mp (hx' i)).1
    · exact ht x hxt fun i => (lt_min_iff.mp (hx' i)).2
  · intro x _
    by_cases hx : x ∈ U
    · exact ⟨U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx), b+1, lt_add_one _, fun _ hy _ => hy⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hm x) hx)
    obtain ⟨a,ha,hax⟩ := exists_between (lt_of_not_ge hi)
    refine ⟨{y | a < h i y}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (hc i)).mem_nhds hax), a, ha, fun y hy hy' => ?_⟩
    exact False.elim ((hy' i).not_gt hy)

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {r : ℕ}
  (n : ℕ) [NeZero n]
local notation "I" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K r

/-- The height of an infinite adelic matrix in one complex coordinate. -/
def archPlaceHeight (v : I) (x : G) : ℝ :=
  radialHeight n (linearModel (IsTotallyComplex.isComplex v) r (infiniteCoordinates K r x v)).val

omit [NeZero n] in
theorem continuous_archPlaceHeight (v : I) : Continuous (archPlaceHeight (r := r) n v) := by
  let e := linearModel (IsTotallyComplex.isComplex v) r
  have hc : Continuous (fun y => radialHeight n (e y).val) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact ((contDiffAt_radialHeight n (e y).isUnit).continuousAt.comp
      Units.continuous_val.continuousAt).comp e.continuous.continuousAt
  exact hc.comp ((continuous_apply v).comp (infiniteCoordinates K r).continuous)

theorem mem_standardInfiniteCompact_of_archPlaceHeight (x : G)
    (hx : ∀ v, archPlaceHeight n v x ≤ 2 * (r : ℝ)) : x ∈ standardInfiniteCompact K r := by
  apply (mem_standardInfiniteCompact_iff K r x).mpr
  constructor
  · intro v
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex v.val)) v.property)
  · intro v
    exact unitary_of_radialHeight_le (NeZero.pos n)
      (linearModel (IsTotallyComplex.isComplex v.val) r (infiniteCoordinates K r x v.val)).isUnit
      (hx v.val)

variable [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ]

theorem archLinearPower_zero_ne_iff (R : I → ℝ) (x : G) :
    archLinearPower μ n R 0 x ≠ 0 ↔ ∀ v, archPlaceHeight n v x < R v := by
  rw [archLinearPower, prod_ne_zero_iff]
  simp only [mem_univ, forall_true_left]
  apply forall_congr'
  intro v
  let g := linearModel (IsTotallyComplex.isComplex v) r (infiniteCoordinates K r x v)
  change weightedRadialCutoff n (R v) g.val ≠ 0 ↔ radialHeight n g.val < R v
  constructor
  · intro h
    by_contra! hle
    apply h
    rw [weightedRadialCutoff, radialCutoff, ite_eq_left g.isUnit,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle), Complex.ofReal_zero, smul_zero]
  · intro hlt he
    have hpos := weightedRadialCutoff_pos (NeZero.pos n) g.isUnit hlt
    rw [he] at hpos
    exact lt_irrefl _ hpos

/-- Constant radii suffice to support the initial test of the matching power
family inside any prescribed open neighborhood of the standard compact. -/
theorem exists_archLinearPower_support [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [IsHaarMeasure m] {U : Set G} (ho : IsOpen U)
    (hU : (standardInfiniteCompact K r : Set G) ⊆ U) :
    ∃ R : ℝ, 0 < (archLinearPower μ n (fun _ : I => R) 0 (1 : G)).re ∧
      Function.support (archLinearPower μ n (fun _ : I => R) 0 : G → ℂ) ⊆ U := by
  obtain ⟨_,hf⟩ := archLinearPower_scaled μ n m
  let b : ℝ := 2 * (r : ℝ)
  have hd := (hf (fun _ => b+1)).2.2.1
  obtain ⟨a,ha,h⟩ := exists_uniform_cutoff (archPlaceHeight (r := r) (K := K) n)
    (continuous_archPlaceHeight n) ho
    (fun x hx => hU (mem_standardInfiniteCompact_of_archPlaceHeight n x hx)) hd
  let c := min a (b+1)
  have hc : b < c := lt_min ha (lt_add_one _)
  refine ⟨c, ?_, ?_⟩
  · have hne : archLinearPower μ n (fun _ : I => c) 0 (1 : G) ≠ 0 := by
      rw [archLinearPower_zero_ne_iff]
      intro v
      simpa only [archPlaceHeight, map_one, Pi.one_apply, Units.val_one, radialHeight_one] using hc
    obtain ⟨hle,him⟩ := archLinearPower_nonneg μ n (fun _ : I => c) 0 (1 : G)
    exact lt_of_le_of_ne hle (fun he => hne (Complex.ext he.symm him))
  · intro x hx
    have hlt := (archLinearPower_zero_ne_iff n μ (fun _ : I => c) x).mp hx
    apply h x _ (fun v => (lt_min_iff.mp (hlt v)).1)
    apply subset_tsupport _
    exact (archLinearPower_zero_ne_iff n μ _ x).mpr fun v => (lt_min_iff.mp (hlt v)).2

end Langlands.KazhdanPatterson.KPArchRadial
