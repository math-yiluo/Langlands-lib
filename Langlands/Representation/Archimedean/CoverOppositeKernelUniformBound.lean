import Langlands.Representation.Archimedean.CoverOppositeKernelOperator

/-!
# Uniform supremum bound for the normalized split kernel

The integral of the norm of the translated section has the same modular
normalization as the matrix coefficient. Polynomial growth of the test
character and a weighted moment of the seed bound this integral uniformly.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]

local notation "K" => R.coverMaximalCompact p
local notation "M" => Subgroup.comap (Subgroup.subtype (R.coverMaximalCompact p)) (P.coverM p)
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "X" => fun Y : W => P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))
local notation "c" => fun Y : W => κ (R.coverExp p (Y : R.lieAlgebra))
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)
local notation "Ω" => (QuotientGroup.mk : K → P.CoverCompactQuotient p) ⁻¹'
  range (P.coverOppositeCompactCoordinate p hp hP)
local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ
local notation "λchart" => P.coverOppositeChartMeasure p hp hP μ
local notation "mass" => P.coverOppositePowerMass p hp hP μ
local notation "scale" => P.coverSplitMatrixCoefficientScale p hp ν
local notation "ℓ" => P.normalizedSplitParameter ν
local notation "τ" => P.coverOppositeTestParameter p hp ν
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)

/-- The compact integral of the norm of the split translate after removal
of the modular split scalar. -/
def coverNormalizedSplitSectionL1 (F : P.inducedSmooth p σ ν) (s : ℝ) : ℝ :=
  ‖scale s‖⁻¹ * ∫ k : K, ‖P.inducedSmoothTranslateCompact p F (a s) k‖ ∂μ

include η in
/-- The normalized compact norm is the integral of the norm of the localized
seed times the absolute value of the test character after dilation. -/
theorem coverNormalizedSplitSectionL1_eq_integral
    (hσ : ∀ (m : P.coverM p) (v : V), ‖σ m v‖ = ‖v‖)
    (hr : P.IsAmbientRegular) (s : ℝ) (F : P.inducedSmooth p σ ν)
    (seed : C(K, V)) {N : ℕ} (hN : N ≠ 0)
    (hF : ∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) :
    P.coverNormalizedSplitSectionL1 p hp μ F s = ∫ Y : W,
      ‖Complex.exp (τ (X (P.oppositeDilation s Y)))‖ *
        ‖P.coverOppositeMatrixSeed p hp hP ν seed N Y‖ ∂Λ := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let q := P.inducedSmoothTranslateCompact p F (a s)
  let f (k : K) := ‖q k‖
  let D := P.oppositeDilation s
  let w := P.coverOppositeMatrixSeed p hp hP ν seed N
  let g (Z : W) := ‖Complex.exp (τ (X Z))‖ * ‖w (D.symm Z)‖
  let d := P.coverOppositeChartDensity p hp hP
  let δ := (P.coverOppositeDilationMeasureFactor p hp s).toReal
  let C := ‖Complex.exp (ℓ (s • P.regularElement))‖
  have hf : Integrable f μ := q.continuous.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hs (k : K) (hk : k ∉ Ω) : f k = 0 := by
    have he := P.inducedSmooth_apply_coverKANCoordinates p hp hP F ((a s)⁻¹ * (k : E))
    have hkc : κ ((a s)⁻¹ * (k : E)) ∉ Ω :=
      fun h => hk ((P.coverCompactCoordinate_inv_split_mem_oppositeCell_iff p hp hP s k).mp h)
    have hw : P.coverCompactOppositeWeight p (κ ((a s)⁻¹ * (k : E))) = 0 :=
      by_contra fun h => hkc (P.mk_mem_range_coverOppositeCompactCoordinate_of_weight_ne_zero
        p hp hP hr _ h)
    simp only [f, q, inducedSmoothTranslateCompact, ContinuousMap.coe_mk, he, hF,
      coverLocalizedCompactSection_apply, hw, Complex.ofReal_zero, zero_pow hN, zero_smul,
      smul_zero, norm_zero]
  have hfiber (Z : W) (m : M) : f (P.coverOppositeCompactProduct p hp hP (Z, m)) = f (c Z) := by
    let m' : P.coverM p := ⟨((m : K) : E), m.property⟩
    change ‖q (c Z * ιM m')‖ = ‖q (c Z)‖
    rw [P.inducedSmoothTranslateCompact_mul_coverM p hp hP F (a s), hσ]
  have hc : (∫ k, f k ∂μ) = ∫ Z : W, f (c Z) ∂λchart := by
    rw [P.integral_coverOppositeCompactProduct p hp hP μ η f hf hs]
    simp only [hfiber, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hd : Measurable d := (P.continuous_coverOppositeChartDensity p hp hP).measurable
  have hchart : (Λ).withDensity (fun Z => (d Z)⁻¹) = λchart :=
    withDensity_inv_same hd (ae_of_all _ (P.coverOppositeChartDensity_ne_zero p hp hP))
      (ae_of_all _ (P.coverOppositeChartDensity_ne_top p hp hP))
  have hchartInt : (∫ Z, f (c Z) ∂λchart) = C * ∫ Z, g Z ∂Λ := by
    rw [← hchart, integral_withDensity_eq_integral_toReal_smul (μ := Λ)
      (f := fun Z => (d Z)⁻¹) hd.inv
      (ae_of_all _ fun Z => (ENNReal.inv_ne_top.mpr
        (P.coverOppositeChartDensity_ne_zero p hp hP Z)).lt_top) (fun Z => f (c Z)),
      ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun Z => ?_)
    have hvalue := P.inducedSmooth_apply_inv_split_mul_oppositeDilation p hp hP F s (D.symm Z)
    rw [LinearEquiv.apply_symm_apply] at hvalue
    have hτ : Complex.exp (τ (X Z)) =
        Complex.exp (-((P.coverSplitLogModularCharacter p hp (X Z) : ℝ) : ℂ)) *
          Complex.exp (ℓ (X Z)) := by
      rw [← Complex.exp_add]
      congr 1
      change ℓ (X Z) - ((P.coverSplitLogModularCharacter p hp (X Z) : ℝ) : ℂ) = _
      abel
    change ((P.coverOppositeChartDensity p hp hP Z)⁻¹).toReal *
      ‖F.val ((a s)⁻¹ * (c Z : E))‖ = C * g Z
    rw [P.coverOppositeChartDensity_eq_exp p hp hP, hvalue, hF, coverLocalizedCompactSection_apply]
    simp only [g, w, C, coverOppositeMatrixSeed]
    rw [hτ]
    simp only [Complex.exp_sub, Complex.exp_add, Complex.exp_neg, div_eq_mul_inv,
      norm_mul, norm_inv, norm_smul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.norm_exp, Complex.ofReal_re,
      coverOppositeCoordinateWeight]
    ac_rfl
  have hmap : (∫ Y, g (D Y) ∂Λ) = δ * ∫ Z, g Z ∂Λ := by
    have hD : MeasurableEmbedding D := D.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [← hD.integral_map, P.map_oppositeDilation_coverOppositeModularMeasure p hp hP μ s]
    exact integral_smul_measure g (P.coverOppositeDilationMeasureFactor p hp s)
  have hδ : 0 < δ := P.coverOppositeDilationMeasureFactor_toReal_pos p hp s
  have hC : C ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  have hscale : ‖scale s‖ = C * δ⁻¹ := by
    rw [coverSplitMatrixCoefficientScale, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
  change ‖scale s‖⁻¹ * (∫ k, f k ∂μ) = _
  calc
    _ = (C⁻¹ * C) * (δ * ∫ Z, g Z ∂Λ) := by
      rw [hc, hchartInt, hscale, mul_inv, inv_inv]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hC, one_mul, ← hmap]
      simp only [g, LinearEquiv.symm_apply_apply, w, D]

omit [Measure.IsMulRightInvariant μ] [MeasurableSpace M] [BorelSpace M]
  [BorelSpace (P.CoverCompactQuotient p)] [BorelSpace P.oppositePair.nilradicalLieSpace] in
/-- The operator norm is controlled by the normalized compact integral of
the translated section norm. -/
theorem norm_coverNormalizedSplitKernelOperator_le [CompactSpace K] [CompleteSpace V]
    (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ) (hMass : 0 < mass N) :
    ‖P.coverNormalizedSplitKernelOperator p hp hP μ F w N s‖ ≤
      ‖w‖ * P.coverNormalizedSplitSectionL1 p hp μ F s / mass N := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let q := P.inducedSmoothTranslateCompact p F (a s)
  let A := ‖w‖ * P.coverNormalizedSplitSectionL1 p hp μ F s / mass N
  have hA : 0 ≤ A := by
    dsimp [A, coverNormalizedSplitSectionL1]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _))) hMass.le
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hA (norm_nonneg _))).2
  intro x
  let f (k : K) := inner ℂ w (u (x * k⁻¹)) • q k
  have hi : Integrable (fun k : K => ‖w‖ * ‖u‖ * ‖q k‖) μ :=
    (q.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hb (k : K) : ‖f k‖ ≤ ‖w‖ * ‖u‖ * ‖q k‖ := by
    dsimp only [f]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))) (norm_nonneg _)
  rw [P.coverNormalizedSplitKernelOperator_apply, P.coverNormalizedSplitKernel_apply, norm_smul,
    norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMass.le]
  calc
    _ ≤ (mass N)⁻¹ * ‖scale s‖⁻¹ * ∫ k, ‖w‖ * ‖u‖ * ‖q k‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi (ae_of_all _ hb)) (by positivity)
    _ = _ := by
      rw [integral_const_mul]
      dsimp [A, coverNormalizedSplitSectionL1, q]
      ring

include hP η in
/-- One moment threshold suffices for a uniform bound on compact parameter
sets at all nonnegative split times. -/
theorem exists_coverNormalizedSplitSectionL1_le
    (hσ : ∀ (m : P.coverM p) (v : V), ‖σ m v‖ = ‖v‖)
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q) (seed : C(K, V)) :
    ∃ N₀ : ℕ, ∃ A ≥ (0 : ℝ), ∀ N ≥ N₀, N ≠ 0 → ∀ ν ∈ Q,
      ∀ s ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p σ ν),
        (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
        P.coverNormalizedSplitSectionL1 p hp μ F s ≤ A := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let L (ν : P.ComplexDual) := P.complexDualToRealCLM (P.coverOppositeTestParameter p hp ν)
  have hL : Continuous L := P.continuous_complexDualToRealCLM.comp
    ((continuous_id.add continuous_const).sub continuous_const)
  have hnormL : Continuous (fun l : P.splitPart →L[ℝ] ℂ => ‖l‖) :=
    @continuous_norm (P.splitPart →L[ℝ] ℂ) _
  obtain ⟨B, hB⟩ := hQ.bddAbove_image (hnormL.comp hL).continuousOn
  obtain ⟨C, hC, m, hgrowth⟩ := P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP B
  obtain ⟨D, hD, ε, hε, hdil⟩ := P.exists_norm_oppositeDilation_le
  obtain ⟨N₀, M₀, hM, hmoment⟩ := P.exists_coverOppositeMatrixSeed_moment_le p hp hP μ hQ seed m
  let A := C * (max 1 D) ^ m
  refine ⟨N₀, A * M₀, by dsimp [A]; positivity, fun N hN hN₀ ν hν s hs F hF => ?_⟩
  have hδ (Y : W) : ‖P.oppositeDilation s Y‖ ≤ D * ‖Y‖ := by
    have h : Real.exp (-s * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (hdil s hs Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD.le h) (norm_nonneg _))
  have hparam (Y : W) : ‖Complex.exp (P.coverOppositeTestParameter p hp ν (X (P.oppositeDilation s Y)))‖ ≤
      A * (1 + ‖Y‖) ^ m := by
    have hbase : 1 + ‖P.oppositeDilation s Y‖ ≤ max 1 D * (1 + ‖Y‖) := by
      calc
        _ ≤ 1 + D * ‖Y‖ := add_le_add_right (hδ Y) 1
        _ ≤ max 1 D + max 1 D * ‖Y‖ := add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        _ = _ := by ring
    calc
      _ ≤ C * (1 + ‖P.oppositeDilation s Y‖) ^ m :=
        hgrowth (L ν) (hB ⟨ν, hν, rfl⟩) _
      _ ≤ C * (max 1 D * (1 + ‖Y‖)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (zero_le_one.trans hC)
      _ = _ := by rw [mul_pow, mul_assoc]
  let z := P.coverOppositeMatrixSeed p hp hP ν seed N
  obtain ⟨hi, hI⟩ := hmoment N hN ν hν
  rw [P.coverNormalizedSplitSectionL1_eq_integral p hp hP μ η hσ hr s F seed hN₀ hF]
  calc
    _ ≤ ∫ Y : W, A * ((1 + ‖Y‖) ^ m * ‖z Y‖) ∂Λ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hi.const_mul A)
      exact ae_of_all _ fun Y => (mul_le_mul_of_nonneg_right (hparam Y) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)
    _ ≤ A * M₀ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hI (by dsimp [A]; positivity)

end Langlands.RealReductive.ParabolicPair
