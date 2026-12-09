import Langlands.Representation.Archimedean.CoverOppositeCoefficientEstimate
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Polynomial growth of the test difference on the lifted opposite chart

The split logarithm is smooth with value zero at the chart origin. A local
bound for the split character and its global polynomial bound combine to
control the difference of the twisted test from its identity value.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup
open scoped ContDiff Manifold _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "c" => fun Y : W =>
  P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))

/-- The logarithmic split coordinate of the lifted opposite exponential. -/
def coverOppositeSplitCoordinate (Y : W) : P.splitPart :=
  P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))

local notation "X" => P.coverOppositeSplitCoordinate p hp hP

/-- The logarithmic split coordinate on the lifted opposite exponential chart
is smooth. -/
theorem contDiff_coverSplitCoordinate_opposite :
    ContDiff ℝ ∞ X := by
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  obtain ⟨H, hH, hcoord⟩ := P.exists_coverSplitCoordinate_base p hp hP
  have hexp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  have h := hH.comp (hexp.comp P.oppositePair.nilradicalLieSpace.subtypeL.contDiff.contMDiff)
  change ContDiff ℝ ∞ (fun Y : W => X Y)
  simpa only [coverOppositeSplitCoordinate, hcoord, Function.comp_def, R.project_coverExp p hp,
    Submodule.subtypeL_apply] using h.contDiff

/-- The logarithmic split coordinate is bounded by the norm of the opposite
coordinate near zero. -/
theorem exists_norm_coverSplitCoordinate_opposite_le :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ Y : W, ‖Y‖ ≤ r → ‖X Y‖ ≤ C * ‖Y‖ := by
  have hd : ContDiffAt ℝ 1 X 0 :=
    ((P.contDiff_coverSplitCoordinate_opposite p hp hP).of_le (by exact_mod_cast le_top)).contDiffAt
  obtain ⟨C, U, hU, hLip⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hX0 : X (0 : W) = 0 := by
    change P.coverSplitCoordinate p hp hP (R.coverExp p 0) = 0
    rw [R.coverExp_zero p hp]
    exact P.coverSplitCoordinate_compact p hp hP 1
  refine ⟨r / 2, by positivity, C, C.coe_nonneg, fun Y hY => ?_⟩
  have hY' : Y ∈ Metric.ball (0 : W) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h := hLip.dist_le_mul Y (hball hY') 0 (hball (Metric.mem_ball_self hr))
  simpa only [hX0, dist_zero_right] using h

variable {V : Type*} [NormedAddCommGroup V]

/-- On bounded sets of split parameters, a local linear difference bound for
the compact section gives a uniform polynomial first-order bound for the
twisted test. -/
theorem exists_coverOppositeTwistedSection_sub_le [NormedSpace ℂ V] (L : ℝ) (hL : 0 ≤ L)
    (ρ : ℝ) (hρ : 0 < ρ) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ C ≥ (1 : ℝ), ∃ m : ℕ, ∀ (ℓ : P.splitPart →L[ℝ] ℂ), ‖ℓ‖ ≤ L →
      ∀ (v : C(K, V)) (D : ℝ), 0 ≤ D →
      (∀ Y : W, ‖Y‖ ≤ ρ → ‖v (c Y) - v 1‖ ≤ D * ‖Y‖) →
      ∀ Y : W, ‖P.coverOppositeTwistedSection p hp hP v ℓ Y - v 1‖ ≤
        C * (‖v‖ + D) * ‖Y‖ * (1 + ‖Y‖) ^ m := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨ε, hε, B, hB, hX⟩ := P.exists_norm_coverSplitCoordinate_opposite_le p hp hP
  obtain ⟨A, hA, m, hAexp⟩ := P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP L
  let M := L * B
  have hM : 0 ≤ M := mul_nonneg hL hB
  have hM₁ : 0 < 1 + M := by positivity
  let r := min ρ (min ε (1 / (1 + M)))
  have hr : 0 < r := lt_min hρ (lt_min hε (by positivity))
  let C₀ := 1 + 2 * M + (A + 1) / r
  have hAr : 0 ≤ (A + 1) / r := div_nonneg (by linarith) hr.le
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; linarith
  refine ⟨C₀, hC₀, m, fun ℓ hℓ v D hD hv Y => ?_⟩
  let w := (1 + ‖Y‖) ^ m
  have hw : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg Y))
  let a := P.coverOppositeParameterFactor p hp hP ℓ Y
  change ‖a • v (c Y) - v 1‖ ≤ C₀ * (‖v‖ + D) * ‖Y‖ * w
  by_cases hY : ‖Y‖ ≤ r
  · have hYε : ‖Y‖ ≤ ε := hY.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hYρ : ‖Y‖ ≤ ρ := hY.trans (min_le_left _ _)
    have hYr : ‖Y‖ ≤ 1 / (1 + M) :=
      hY.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hparam : ‖ℓ (X Y)‖ ≤ M * ‖Y‖ := calc
      _ ≤ ‖ℓ‖ * ‖X Y‖ := ℓ.le_opNorm _
      _ ≤ L * (B * ‖Y‖) :=
        mul_le_mul hℓ (hX Y hYε) (norm_nonneg _) hL
      _ = M * ‖Y‖ := (mul_assoc _ _ _).symm
    have hsmall : ‖ℓ (X Y)‖ ≤ 1 := by
      have h := (le_div_iff₀ hM₁).mp hYr
      linarith [norm_nonneg Y, mul_comm M ‖Y‖]
    have ha : ‖a - 1‖ ≤ (2 * M) * ‖Y‖ := by
      exact (Complex.norm_exp_sub_one_le hsmall).trans
        (by rw [mul_assoc]; gcongr)
    have hdecomp : a • v (c Y) - v 1 =
        (a - 1) • v (c Y) + (v (c Y) - v 1) := by
      rw [sub_smul, one_smul]
      abel
    have hCM : 2 * M ≤ C₀ := by dsimp [C₀]; linarith
    calc
      _ ≤ ‖a - 1‖ * ‖v (c Y)‖ + ‖v (c Y) - v 1‖ := by
        rw [hdecomp]
        simpa only [norm_smul] using norm_add_le ((a - 1) • v (c Y)) (v (c Y) - v 1)
      _ ≤ (2 * M * ‖Y‖) * ‖v‖ + D * ‖Y‖ :=
        add_le_add (mul_le_mul ha (v.norm_coe_le_norm _) (norm_nonneg _) (by positivity))
          (hv Y hYρ)
      _ = (2 * M * ‖v‖ + D) * ‖Y‖ := by ring
      _ ≤ C₀ * (‖v‖ + D) * ‖Y‖ := by
        rw [mul_add]
        exact mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))
            (le_mul_of_one_le_left hD hC₀)) (norm_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hw
  · have hrY : r ≤ ‖Y‖ := le_of_not_ge hY
    have hCr : A + 1 ≤ C₀ * ‖Y‖ := calc
      _ = ((A + 1) / r) * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ C₀ * ‖Y‖ := mul_le_mul (by dsimp [C₀]; linarith) hrY hr.le (by positivity)
    calc
      _ ≤ ‖a‖ * ‖v (c Y)‖ + ‖v 1‖ := by
        simpa only [norm_smul] using norm_sub_le (a • v (c Y)) (v 1)
      _ ≤ (A * w) * ‖v‖ + w * ‖v‖ :=
        add_le_add (mul_le_mul (hAexp ℓ hℓ Y) (v.norm_coe_le_norm _) (norm_nonneg _)
          (by positivity)) ((v.norm_coe_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) hw))
      _ = (A + 1) * ‖v‖ * w := by ring
      _ ≤ (C₀ * ‖Y‖) * (‖v‖ + D) * w := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hCr (le_add_of_nonneg_right hD) (norm_nonneg _) (by positivity))
          (zero_le_one.trans hw)
      _ = _ := by ring

variable [InnerProductSpace ℂ V] [LocallyCompactSpace (P.coverContractingParabolic p)]

/-- The modular coefficient test satisfies the first-order polynomial bound
with constants uniform over bounded sets of the conjugate shifted
parameters. -/
theorem exists_coverOppositeMatrixTest_sub_le (L : ℝ) (hL : 0 ≤ L)
    (ρ : ℝ) (hρ : 0 < ρ) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ C ≥ (1 : ℝ), ∃ m : ℕ,
      ∀ (ν : P.ComplexDual),
        ‖Complex.conjCLE.toContinuousLinearMap.comp
          (P.complexDualToRealCLM (P.coverOppositeTestParameter p hp ν))‖ ≤ L →
        ∀ (v : C(K, V)) (D : ℝ), 0 ≤ D →
        (∀ Y : W, ‖Y‖ ≤ ρ → ‖v (c Y) - v 1‖ ≤ D * ‖Y‖) →
        ∀ Y : W, ‖P.coverOppositeMatrixTest p hp hP ν v Y - v 1‖ ≤
          C * (‖v‖ + D) * ‖Y‖ * (1 + ‖Y‖) ^ m := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨C, hC, m, h⟩ := P.exists_coverOppositeTwistedSection_sub_le p hp hP (V := V) L hL ρ hρ
  refine ⟨C, hC, m, fun ν hν v D hD hv Y => ?_⟩
  rw [P.coverOppositeMatrixTest_eq_twisted p hp hP ν]
  exact h _ hν v D hD hv Y

end Langlands.RealReductive.ParabolicPair
