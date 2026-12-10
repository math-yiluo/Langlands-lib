import Langlands.Analysis.CompactlySupportedTranslateAverage
import Langlands.Representation.Archimedean.CoverLocalTest
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Convolution of compactly supported Schwartz tests -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory Set Filter Topology
open scoped CompactlySupported Pointwise

namespace Langlands.Analysis

/-- Differentiate a scalar integral when the integrands and their derivatives
are continuous and have support in a fixed compact set near the parameter. -/
theorem hasDerivAt_integral_of_compact_support {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {F D : ℝ × X → ℂ}
    (hF : Continuous F) (hD : Continuous D)
    (hF₀ : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x ∉ S, F (t, x) = 0)
    (hD₀ : ∀ x ∉ S, D (0, x) = 0)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, HasDerivAt (fun s => F (s, x)) (D (t, x)) t) :
    HasDerivAt (fun t => ∫ x, F (t, x) ∂μ) (∫ x, D (0, x) ∂μ) 0 := by
  let ν := μ.restrict S
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hFν (t : ℝ) : Continuous (fun x => F (t, x)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hDν (t : ℝ) : Continuous (fun x => D (t, x)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hS).bddAbove_image hD.norm.continuousOn
  have hi : Integrable (fun x => F (0, x)) ν :=
    (hFν 0).continuousOn.integrableOn_compact hS
  have hb : ∀ᵐ x ∂ν, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D (t, x)‖ ≤ B := by
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx t ht
    exact hB ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t x => F (t, x)) (F' := fun t x => D (t, x))
    hI (Eventually.of_forall fun t => (hFν t).aestronglyMeasurable) hi
    (hDν 0).aestronglyMeasurable hb (integrable_const B)
    (Eventually.of_forall fun x t ht => hd t ht x)).2
  rw [show (∫ x, D (0, x) ∂ν) = ∫ x, D (0, x) ∂μ from
    setIntegral_eq_integral_of_forall_compl_eq_zero hD₀] at hdiff
  exact hdiff.congr_of_eventuallyEq (EventuallyEq.symm
    (Filter.mem_of_superset hI fun t ht => setIntegral_eq_integral_of_forall_compl_eq_zero (hF₀ t ht)))

end Langlands.Analysis

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p

include hp in
/-- Each lifted left or right one-parameter subgroup is continuous in the
real parameter. -/
theorem continuous_coverLeftRightOneParameter (i : Dir) :
    Continuous (fun t : ℝ => Γ i (Multiplicative.ofAdd t)) := by
  have hline (X : R.lieAlgebra) : Continuous (fun t : ℝ => R.coverExp p (t • X)) :=
    (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  cases i with
  | inl X =>
      simpa only [coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inl_apply,
        R.coverOneParameter_apply p hp] using (hline X).prodMk (continuous_const (y := (1 : E)))
  | inr X =>
      simpa only [coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inr_apply,
        R.coverOneParameter_apply p hp] using (continuous_const (y := (1 : E))).prodMk (hline X)

omit [IsTopologicalGroup E] in
/-- A derivative given at every point of the orbit at parameter zero gives
the derivative at every real parameter along the same one-parameter subgroup. -/
theorem hasDerivAt_coverOrbit_at {D D' : E × E → ℂ} (i : Dir)
    (hd : ∀ z, HasDerivAt (fun s : ℝ => D (z * Γ i (Multiplicative.ofAdd s))) (D' z) 0)
    (z : E × E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => D (z * Γ i (Multiplicative.ofAdd s)))
      (D' (z * Γ i (Multiplicative.ofAdd t))) t := by
  have h := hd (z * Γ i (Multiplicative.ofAdd t))
  rw [← sub_self t] at h
  convert h.comp_sub_const t t using 1
  funext s
  have hs : Multiplicative.ofAdd t * Multiplicative.ofAdd (s - t) = Multiplicative.ofAdd s := by
    change Multiplicative.ofAdd (t + (s - t)) = _
    congr 1
    ring
  rw [mul_assoc, ← map_mul, hs]

omit [IsTopologicalGroup E] in
private theorem orbitWords_diagonal {f : E → ℂ} {D : List Dir → E × E → ℂ}
    (h₀ : D [] = coverLeftRightOrbit f)
    (hd : ∀ i w z, HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
      (D (i :: w) z) 0) (w : List Dir) (g : E) (z : E × E) :
    D w ((g, g) * z) = D w z := by
  induction w generalizing z with
  | nil =>
      rw [h₀]
      simp [coverLeftRightOrbit, mul_assoc]
  | cons i w ih =>
      apply (hd i w ((g, g) * z)).unique
      convert hd i w z using 1
      funext t
      rw [mul_assoc, ih]

include hp in
private theorem orbitWords_eq_zero_off {f : E → ℂ} {D : List Dir → E × E → ℂ}
    (h₀ : D [] = coverLeftRightOrbit f)
    (hd : ∀ i w z, HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
      (D (i :: w) z) 0) (w : List Dir) (z : E × E)
    (hz : z.1⁻¹ * z.2 ∉ tsupport f) : D w z = 0 := by
  induction w generalizing z with
  | nil =>
      rw [h₀]
      change f (z.1⁻¹ * z.2) = 0
      exact image_eq_zero_of_notMem_tsupport hz
  | cons i w ih =>
      let c : ℝ → E × E := fun t => z * Γ i (Multiplicative.ofAdd t)
      have hc : Continuous c := continuous_const.mul (R.continuous_coverLeftRightOneParameter p hp i)
      have h₀c : c 0 = z := by
        have h : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
        simp [c, h]
      have hc₁ : Continuous (fun t => (c t).1⁻¹ * (c t).2) := (hc.fst.inv).mul hc.snd
      have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (c t).1⁻¹ * (c t).2 ∉ tsupport f :=
        hc₁.continuousAt (isClosed_closure.isOpen_compl.mem_nhds (by rwa [h₀c]))
      exact (hd i w z).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
        (hn.mono fun t ht => ih (c t) ht))

private def leftWord : List Dir → List Dir
  | [] => []
  | .inl X :: w => .inl X :: leftWord w
  | .inr _ :: w => leftWord w

private def rightWord : List Dir → List Dir
  | [] => []
  | .inl _ :: w => rightWord w
  | .inr X :: w => .inr X :: rightWord w

omit [IsTopologicalGroup E] in
private theorem hasDerivAt_convolutionIntegrand {D₁ D₂ : List Dir → E × E → ℂ}
    (hd₁ : ∀ i w z, HasDerivAt (fun t : ℝ => D₁ w (z * Γ i (Multiplicative.ofAdd t)))
      (D₁ (i :: w) z) 0)
    (hd₂ : ∀ i w z, HasDerivAt (fun t : ℝ => D₂ w (z * Γ i (Multiplicative.ofAdd t)))
      (D₂ (i :: w) z) 0) (w : List Dir) (i : Dir) (z : E × E) (g : E) (t : ℝ) :
    let c := fun s : ℝ => z * Γ i (Multiplicative.ofAdd s)
    HasDerivAt (fun s : ℝ => D₁ (leftWord R w) ((c s).1, g) * D₂ (rightWord R w) (g, (c s).2))
      (D₁ (leftWord R (i :: w)) ((c t).1, g) * D₂ (rightWord R (i :: w)) (g, (c t).2)) t := by
  cases i with
  | inl X =>
      simpa only [leftWord, rightWord, coverLeftRightOneParameter, MonoidHom.comp_apply,
        MonoidHom.inl_apply, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, mul_one]
        using (R.hasDerivAt_coverOrbit_at p (.inl X) (hd₁ (.inl X) (leftWord R w)) (z.1, g) t).mul_const
          (D₂ (rightWord R w) (g, z.2))
  | inr X =>
      simpa only [leftWord, rightWord, coverLeftRightOneParameter, MonoidHom.comp_apply,
        MonoidHom.inr_apply, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, mul_one]
        using (R.hasDerivAt_coverOrbit_at p (.inr X) (hd₂ (.inr X) (rightWord R w)) (g, z.2) t).const_mul
          (D₁ (leftWord R w) (z.1, g))

variable [T2Space E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

include hp in
private def orbitWordTest (f : C_c(E, ℂ)) (D : List Dir → E × E → ℂ)
    (h₀ : D [] = coverLeftRightOrbit (f : E → ℂ)) (hc : ∀ w, Continuous (D w))
    (hd : ∀ i w z, HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
      (D (i :: w) z) 0) (w : List Dir) : C_c(E, ℂ) :=
  ⟨⟨fun g => D w (1, g), (hc w).comp (continuous_const.prodMk continuous_id)⟩,
    f.hasCompactSupport.of_isClosed_subset isClosed_closure
      (closure_minimal (fun g hg => not_not.mp fun hn => hg
        (orbitWords_eq_zero_off R p hp h₀ hd w (1, g) (by simpa using hn))) isClosed_closure)⟩

include hp in
/-- The convolution of two compactly supported Schwartz tests has the mixed
Lie derivatives and weighted integrability of the cover Schwartz space. -/
theorem compactTestConvolution_mem_coverSchwartz (a b : C_c(E, ℂ))
    (ha : (a : E → ℂ) ∈ CoverSchwartzSpace R p μ)
    (hb : (b : E → ℂ) ∈ CoverSchwartzSpace R p μ) :
    (compactlySupportedLeftTranslateAverage μ (ContinuousMap.id E) a b : E → ℂ) ∈
      CoverSchwartzSpace R p μ := by
  obtain ⟨Da, ha₀, hca, hda, _⟩ := ha
  obtain ⟨Db, hb₀, hcb, hdb, _⟩ := hb
  let da := orbitWordTest R p hp a Da ha₀ hca hda
  let db := orbitWordTest R p hp b Db hb₀ hcb hdb
  let B w := compactlySupportedLeftTranslateAverage μ (ContinuousMap.id E)
    (da (leftWord R w)) (db (rightWord R w))
  let D w (z : E × E) := ∫ g, Da (leftWord R w) (z.1, g) * Db (rightWord R w) (g, z.2) ∂μ
  have hDB (w : List Dir) (z : E × E) : D w z = B w (z.1⁻¹ * z.2) := by
    rw [show D w z = _ from integral_mul_left_eq_self
      (fun g => Da (leftWord R w) (z.1, g) * Db (rightWord R w) (g, z.2)) z.1 |>.symm]
    apply integral_congr_ae
    filter_upwards with g
    change Da (leftWord R w) (z.1, z.1 * g) * Db (rightWord R w) (z.1 * g, z.2) =
      Da (leftWord R w) (1, g) * Db (rightWord R w) (1, g⁻¹ * (z.1⁻¹ * z.2))
    rw [← orbitWords_diagonal R p ha₀ hda (leftWord R w) z.1 (1, g),
      ← orbitWords_diagonal R p hb₀ hdb (rightWord R w) (z.1 * g)
        (1, g⁻¹ * (z.1⁻¹ * z.2))]
    simp [mul_assoc]
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · funext z
    rw [hDB]
    simp [B, da, db, orbitWordTest, coverLeftRightOrbit, leftWord, rightWord, ha₀, hb₀,
      compactlySupportedLeftTranslateAverage_apply]
  · intro w
    rw [show D w = fun z : E × E => B w (z.1⁻¹ * z.2) from funext (hDB w)]
    exact (B w).continuous.comp (continuous_fst.inv.mul continuous_snd)
  · intro i w z
    let c : ℝ → E × E := fun t => z * Γ i (Multiplicative.ofAdd t)
    have hc : Continuous c := continuous_const.mul (R.continuous_coverLeftRightOneParameter p hp i)
    let S := ((fun t => (c t).1) '' Icc (-1 : ℝ) 1) * tsupport a
    have hS : IsCompact S := (isCompact_Icc.image hc.fst).mul a.hasCompactSupport
    have hcont (w' : List Dir) : Continuous (fun tg : ℝ × E =>
        Da (leftWord R w') ((c tg.1).1, tg.2) * Db (rightWord R w') (tg.2, (c tg.1).2)) :=
      ((hca _).comp ((hc.fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((hcb _).comp (continuous_snd.prodMk (hc.snd.comp continuous_fst)))
    have hzero (w' : List Dir) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (g : E) (hg : g ∉ S) :
        Da (leftWord R w') ((c t).1, g) * Db (rightWord R w') (g, (c t).2) = 0 := by
      have hng : (c t).1⁻¹ * g ∉ tsupport a := fun hn =>
        hg ⟨(c t).1, ⟨t, ht, rfl⟩, (c t).1⁻¹ * g, hn, mul_inv_cancel_left _ _⟩
      rw [orbitWords_eq_zero_off R p hp ha₀ hda _ _ hng, zero_mul]
    have h := hasDerivAt_integral_of_compact_support μ hS (hcont w) (hcont (i :: w))
      (hzero w) (hzero (i :: w) 0 (by norm_num))
      (fun t _ g => hasDerivAt_convolutionIntegrand R p hda hdb w i z g t)
    have h₀c : c 0 = z := by
      have he : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
      simp [c, he]
    change HasDerivAt (fun t => D w (c t)) (D (i :: w) (c 0)) 0 at h
    rwa [h₀c] at h
  · intro w m
    have hscale : Continuous (fun g => (coverAlgebraicScale R p g : ℂ) ^ m) :=
      (Complex.continuous_ofReal.comp (R.continuous_coverAlgebraicScale p hp)).pow m
    have hi := (hscale.mul (B w).continuous).integrable_of_hasCompactSupport
      (μ := μ) (B w).hasCompactSupport.mul_left
    apply memLp_one_iff_integrable.mpr
    change Integrable (fun g => (coverAlgebraicScale R p g : ℂ) ^ m * D w (1, g)) μ
    simp only [hDB, inv_one, one_mul]
    exact hi

/-- Convolution of two compactly supported tests, as a value of the cover
Schwartz space. -/
def coverSchwartzTestConvolution (a b : C_c(E, ℂ))
    (ha : (a : E → ℂ) ∈ CoverSchwartzSpace R p μ)
    (hb : (b : E → ℂ) ∈ CoverSchwartzSpace R p μ) : CoverSchwartzSpace R p μ :=
  ⟨compactlySupportedLeftTranslateAverage μ (ContinuousMap.id E) a b,
    R.compactTestConvolution_mem_coverSchwartz p hp μ a b ha hb⟩

end Langlands.RealReductive.RealReductiveGroup
