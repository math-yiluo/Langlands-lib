import Langlands.Global.GeneralLinearResidualBlockSwapImaginaryBound
import Langlands.Global.GeneralLinearResidualBlockSwapStripGrowth
import Mathlib.MeasureTheory.Topology

/-! # Boundary estimates for the shift to the imaginary axis -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology
set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis

/-- A continuation with the prescribed possible pole, analytic and bounded on the
imaginary axis, agreeing with the initial function and bounded on each vertical
line to the right of `σ`. The bound can depend on the line. -/
def IsBoundedContourContinuation (f M : ℂ → ℂ) (cond : Prop) (σ : ℝ) : Prop :=
  1 ≤ σ ∧ Meromorphic M ∧ HasRightHalfPlanePoleProfile M cond ∧
  (∀ z : ℂ, σ < z.re → M z = f z) ∧
  (∃ B : ℝ, ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ M z ∧ ‖M z‖ ≤ B) ∧
  ∀ a : ℝ, σ < a → ∃ D : ℝ, ∀ z : ℂ, z.re = a → ‖M z‖ ≤ D

variable {f M : ℂ → ℂ} {cond : Prop} {σ : ℝ}

/-- A common continuation for three estimates obtained independently from
pole information, the imaginary isometry and absolute convergence. -/
theorem exists_isBoundedContourContinuation
    (hp : HasContinuationWithPoleProfile f cond) (hi : HasBoundedImaginaryContinuation f)
    (hr : ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a → ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ,
      ‖f ((a : ℂ) + (y : ℂ) * I)‖ ≤ D) :
    ∃ (M : ℂ → ℂ) (σ : ℝ), IsBoundedContourContinuation f M cond σ := by
  obtain ⟨s, H, hH, heH, hpH⟩ := hp
  obtain ⟨t, B, M, hM, heM, hb⟩ := hi
  obtain ⟨a₀, ha⟩ := hr
  have he := FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max s t) hH hM
    (fun z hz => (heH z ((le_max_left _ _).trans_lt hz)).trans
      (heM z ((le_max_right _ _).trans_lt hz)).symm)
  let σ := max 1 (max a₀ t)
  have ht : t ≤ σ := (le_max_right a₀ t).trans (le_max_right _ _)
  refine ⟨M, σ, le_max_left _ _, hM, hpH.of_meromorphicEq he,
    fun z hz => heM z (ht.trans_lt hz), ⟨B, hb⟩, ?_⟩
  intro a haσ
  obtain ⟨D, _, hD⟩ := ha a (((le_max_left a₀ t).trans (le_max_right _ _)).trans_lt haσ)
  refine ⟨D, fun z hz => ?_⟩
  rw [heM z (hz.symm ▸ ht.trans_lt haσ)]
  simpa only [← hz, Complex.re_add_im] using hD z.im

private def line (a y : ℝ) := (a : ℂ) + (y : ℂ) * I

private theorem line_re (a y : ℝ) : (line a y).re = a := by simp [line]

private theorem line_tendsto (a y : ℝ) : Tendsto (line a) (𝓝[≠] y) (𝓝[≠] line a y) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (line a) by unfold line; fun_prop).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change line a x ≠ line a y
  intro h
  exact hx (by simpa [line] using congrArg Complex.im h : x = y)

/-- Normalization of a meromorphic function does not change its weighted
vertical integrals. The exceptional points form a discrete set on each line. -/
theorem verticalLineIntegral_mul_toMeromorphicNFOn (hM : Meromorphic M) (W : ℂ → ℂ) (a : ℝ) :
    verticalLineIntegral (W * toMeromorphicNFOn M univ) a = verticalLineIntegral (W * M) a := by
  have he : (toMeromorphicNFOn M univ ∘ line a) =ᶠ[codiscrete ℝ] M ∘ line a := by
    apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
    intro y
    exact (hM.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (line a y))).comp_tendsto
      (line_tendsto a y)
  have hae : ae (volume : Measure ℝ) ≤ codiscrete ℝ := by
    simpa only [Measure.restrict_univ, Filter.codiscrete] using ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ
  exact integral_congr_ae ((he.filter_mono hae).mono fun y hy => congrArg (W (line a y) * ·) hy)

/-- Boundedness on a line avoiding the possible pole gives linear growth of
the cleared numerator there, including its values at removable singularities. -/
theorem HasRightHalfPlanePoleProfile.numerator_growth_on_line
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M)
    {a : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1) {D : ℝ} (hD : ∀ z : ℂ, z.re = a → ‖M z‖ ≤ D) :
    HasPolynomialGrowthOnVerticalStrip a a (rightHalfPlanePoleNumerator M) := by
  have hD₀ := (norm_nonneg _).trans (hD _ (line_re a 0))
  refine ⟨(|a - 1| + 1) * D, 1, by positivity, fun z hz => ?_⟩
  have hza := le_antisymm hz.2 hz.1
  have hzr : 0 ≤ z.re := hza.symm ▸ ha
  have hz₁ : z ≠ 1 := fun h => hne (by simpa [h] using hza.symm)
  have he : line a z.im = z := by rw [← hza]; exact Complex.re_add_im z
  have ht : Tendsto (line a) (𝓝[≠] z.im) (𝓝[≠] z) := by
    have h := line_tendsto a z.im
    rwa [he] at h
  have hNF : ‖toMeromorphicNFOn M univ z‖ ≤ D := by
    have hc := (analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg hM
      (hp.1 z hzr hz₁)).continuousAt.norm
    refine le_of_tendsto (hc.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)) ?_
    filter_upwards [ht.eventually (hM.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (mem_univ z))] with y hy
    change ‖toMeromorphicNFOn M univ (line a y)‖ ≤ D
    rw [hy]
    exact hD _ (line_re a y)
  have hs : ‖z - 1‖ ≤ (|a - 1| + 1) * (1 + |z.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [sub_re, one_re, hza, sub_im, one_im, sub_zero] at h
    nlinarith [mul_nonneg (abs_nonneg (a - 1)) (abs_nonneg z.im)]
  rw [pow_one, (div_eq_iff (sub_ne_zero.mpr hz₁)).mp (hp.numerator_div_sub_one hM hzr hz₁), norm_mul]
  exact (mul_le_mul hNF hs (norm_nonneg _) hD₀).trans (le_of_eq (by ring))

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The shift from the original right integral to the imaginary continuation,
conditional on an exponential strip estimate for the cleared numerator. -/
theorem IsBoundedContourContinuation.verticalLineIntegral_shift
    (h : IsBoundedContourContinuation f M cond σ) {a : ℝ} (ha : σ < a)
    (hg : HasExponentialGrowthOnVerticalStrip 0 a (rightHalfPlanePoleNumerator M))
    {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) source) (hss : HasCompactSupport source)
    (ht : ContDiff ℝ (⊤ : ℕ∞) target) (hts : HasCompactSupport target) (d : Fin n → ℝ) :
    let W := blockSwapContourWeight source target (fun j => (d j : ℂ))
    I * verticalLineIntegral (W * f) a - I * verticalLineIntegral (W * M) 0 =
      (2 * Real.pi : ℂ) * I * (W 1 * rightHalfPlanePoleNumerator M 1) := by
  intro W
  obtain ⟨hσ, hM, hp, he, ⟨B, hb⟩, hr⟩ := h
  obtain ⟨D, hD⟩ := hr a ha
  have h₁ := hσ.trans_lt ha
  have hpoly := hp.numerator_polynomialGrowthOnVerticalStrip hM le_rfl (zero_lt_one.trans h₁) hg
    (hp.numerator_growth_on_line hM le_rfl zero_ne_one (D := B) (fun z hz => (hb z hz).2))
    (hp.numerator_growth_on_line hM (zero_lt_one.trans h₁).le (ne_of_gt h₁) hD)
  have hright : verticalLineIntegral (W * f) a = verticalLineIntegral (W * M) a := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg (W (line a y) * ·) (he (line a y) (by rwa [line_re])).symm
  rw [hright, ← verticalLineIntegral_mul_toMeromorphicNFOn hM W a,
    ← verticalLineIntegral_mul_toMeromorphicNFOn hM W 0]
  exact hp.verticalLineIntegral_shift_of_polynomialGrowth hM le_rfl zero_lt_one h₁ hpoly
    hs hss ht hts d

end Langlands.Global.CuspidalPairEisenstein

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K₀
local notation "fam" => family F N
local notation "J" => blockIndex F N C

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜

set_option maxHeartbeats 2400000 in
/-- The two-block pairing has a common continuation with the indicated pole
profile and both boundary estimates, given the operator pole profile. -/
theorem exists_blockSwapCompactLeviPairingOnLine_boundedContour
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)]
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hc : (fam).IsCuspidalAlong J test) {s : ℝ} {cond : Prop}
    (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond) :
    ∃ (M : ℂ → ℂ) (σ : ℝ), IsBoundedContourContinuation
      (blockSwapCompactLeviPairingOnLine F r t φ test) M cond σ := by
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hsrc := isAutomorphicOn_blockSwapSchemeSection F r t hφ hs
  exact exists_isBoundedContourContinuation
    (blockSwapCompactLeviPairingOnLine_hasContinuationWithPoleProfile F r t std (by omega)
      hs hρ hp hsrc ht hc)
    (blockSwapCompactLeviPairingOnLine_hasBoundedImaginaryContinuation F r t hT hT' hφ hs ht hc)
    (exists_blockSwapCompactLeviPairingOnLine_norm_le F r t std (by omega) hs hρ hsrc ht hc)

end Langlands.Global.GeneralLinearResidual
