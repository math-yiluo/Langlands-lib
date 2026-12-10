import Langlands.Representation.Archimedean.CoverOppositeTestGrowth

/-!
# Vector mass in the lifted opposite chart

The leading pairing of the normalized split translate uses the exact
normalized vector integral of the localized seed. Its error decays
exponentially with the split parameter.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (R.coverMaximalCompact p))

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "c" => fun Y : W =>
  P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))
local notation "L" => P.splitPart →L[ℝ] ℂ
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP
local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ
local notation "mass" => P.coverOppositePowerMass p hp hP μ
local notation "seedParam" => fun ν : P.ComplexDual =>
  -P.complexDualToRealCLM (P.normalizedSplitParameter ν)

omit [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace P.oppositePair.nilradicalLieSpace] in
private theorem continuous_seedParam : Continuous seedParam :=
  (P.continuous_complexDualToRealCLM.comp (continuous_id.add continuous_const)).neg

omit [CompleteSpace V] in
/-- Polynomial first moments of the seed have a common bound for a compact
set of parameters and all powers above a fixed threshold. -/
theorem exists_coverOppositeMatrixSeed_moment_le [IsFiniteMeasure μ]
    {Q : Set P.ComplexDual} (hQ : IsCompact Q) (seed : C(K, V)) (m : ℕ) :
    ∃ N : ℕ, ∃ M ≥ (0 : ℝ), ∀ j ≥ N, ∀ ν ∈ Q,
      Integrable (fun Y : W => (1 + ‖Y‖) ^ m *
        ‖P.coverOppositeMatrixSeed p hp hP ν seed j Y‖) Λ ∧
      ∫ Y : W, (1 + ‖Y‖) ^ m * ‖P.coverOppositeMatrixSeed p hp hP ν seed j Y‖ ∂Λ ≤ M := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  have hnorm : Continuous (fun ℓ : L => ‖ℓ‖) := @continuous_norm L _
  obtain ⟨B, hB⟩ := hQ.bddAbove_image (hnorm.comp P.continuous_seedParam).continuousOn
  obtain ⟨A, hA, n, hAexp⟩ := P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP B
  obtain ⟨N, hN⟩ :=
    P.exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow_modular p hp hP μ (m + n)
  let env (Y : W) := A * ‖seed‖ * ((1 + ‖Y‖) ^ (m + n) * ω Y ^ N)
  have henv : Integrable env Λ := hN.const_mul _
  have henv₀ (Y : W) : 0 ≤ env Y := by
    have := (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1
    dsimp [env]
    positivity
  refine ⟨N, ∫ Y, env Y ∂Λ, integral_nonneg henv₀, fun j hj ν hν => ?_⟩
  have hνB : ‖seedParam ν‖ ≤ B := hB ⟨ν, hν, rfl⟩
  let f (Y : W) := (1 + ‖Y‖) ^ m * ‖P.coverOppositeMatrixSeed p hp hP ν seed j Y‖
  have hf (Y : W) : f Y ≤ env Y := by
    have hω := P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y
    have hωpow := pow_le_pow_of_le_one hω.1 hω.2 hj
    have hsection :
        ‖P.coverOppositeTwistedSection p hp hP seed (seedParam ν) Y‖ ≤
          A * (1 + ‖Y‖) ^ n * ‖seed‖ := by
      rw [coverOppositeTwistedSection, norm_smul]
      exact mul_le_mul (hAexp _ hνB Y) (seed.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    dsimp [f]
    rw [P.coverOppositeMatrixSeed_eq_twisted, norm_smul, Real.norm_of_nonneg (pow_nonneg hω.1 _)]
    calc
      _ ≤ (1 + ‖Y‖) ^ m * (ω Y ^ N * (A * (1 + ‖Y‖) ^ n * ‖seed‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hωpow hsection (norm_nonneg _) (pow_nonneg hω.1 _))
          (by positivity)
      _ = _ := by dsimp [env]; rw [pow_add]; ring
  have hcont : Continuous f := by
    have hc : Continuous (P.coverOppositeTwistedSection p hp hP seed (seedParam ν)) :=
      (P.continuous_coverOppositeTwistedSection p hp hP seed).comp
        (continuous_id.prodMk continuous_const)
    simp only [f, P.coverOppositeMatrixSeed_eq_twisted]
    exact ((continuous_const.add continuous_norm).pow m).mul
      (((P.continuous_coverOppositeCoordinateWeight p hp hP).pow j).smul hc).norm
  have hint : Integrable f Λ := henv.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun Y => by rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]; exact hf Y)
  exact ⟨hint, integral_mono hint henv hf⟩

/-- The normalized vector integral of the localized seed in the modular chart. -/
def coverOppositeVectorMass (ν : P.ComplexDual) (seed : C(K, V)) (N : ℕ) : V :=
  (mass N)⁻¹ • ∫ Y : W, P.coverOppositeMatrixSeed p hp hP ν seed N Y ∂Λ

variable [LocallyCompactSpace E] {σ : P.coverM p →* (V →L[ℂ] V)}

/-- The compact coefficient of a split translate divided by the modular
split scalar and the total mass of the determinant power. -/
def coverNormalizedSplitMatrixCoefficient {ν : P.ComplexDual}
    (F : P.inducedSmooth p σ ν) (v : C(K, V)) (N : ℕ) (s : ℝ) : ℂ :=
  ((mass N : ℝ) : ℂ)⁻¹ *
    ((P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹ * P.coverSplitMatrixCoefficient p μ F v s)

variable [T2Space E] [SecondCountableTopology E]
  [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]
  (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)

include η hσ in
/-- On a compact parameter set, choose a positive power at least `Nmin` so that the
vector mass is close to the seed at the identity. The normalized coefficient
approaches its exact mass pairing at a uniform exponential rate for tests
with a local linear difference bound on the ball of radius `ρ`. -/
theorem exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le_with_lower_bound
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : 0 < ε) (Nmin : ℕ) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ N : ℕ, Nmin ≤ N ∧ N ≠ 0 ∧ 0 < mass N ∧ ∃ A ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ ν ∈ Q, ‖P.coverOppositeVectorMass p hp hP μ ν seed N - seed 1‖ < ε ∧
        ∀ (s : ℝ), 0 ≤ s → ∀ (F : P.inducedSmooth p σ ν) (v : C(K, V)) (D : ℝ), 0 ≤ D →
          (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
          (∀ (k : K) (u : P.coverM p),
            v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) u) =
              σ u⁻¹ (v k)) →
          (∀ Y : W, ‖Y‖ ≤ ρ → ‖v (c Y) - v 1‖ ≤ D * ‖Y‖) →
          ‖P.coverNormalizedSplitMatrixCoefficient p hp hP μ F v N s -
            inner ℂ (v 1) (P.coverOppositeVectorMass p hp hP μ ν seed N)‖ ≤
            A * Real.exp (-s * δ) * (‖v‖ + D) := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let τ (ν : P.ComplexDual) := Complex.conjCLE.toContinuousLinearMap.comp
    (P.complexDualToRealCLM (P.coverOppositeTestParameter p hp ν))
  have hτ : Continuous τ := (Complex.conjCLE.toContinuousLinearMap.postcomp
      (P.splitPart : Type _)).continuous.comp
    (P.continuous_complexDualToRealCLM.comp ((continuous_id.add continuous_const).sub continuous_const))
  have hnorm : Continuous (fun ℓ : L => ‖ℓ‖) := @continuous_norm L _
  obtain ⟨L₀, hL₀⟩ := hQ.bddAbove_image (hnorm.comp hτ).continuousOn
  let L₁ := max 0 L₀
  have hL₁ (ν : P.ComplexDual) (hν : ν ∈ Q) : ‖τ ν‖ ≤ L₁ :=
    (hL₀ ⟨ν, hν, rfl⟩).trans (le_max_right _ _)
  obtain ⟨C, hC, m, hgrowth⟩ :=
    P.exists_coverOppositeMatrixTest_sub_le p hp hP (V := V) L₁ (le_max_left _ _) ρ hρ
  obtain ⟨N₀, M, hM, hMoment⟩ :=
    P.exists_coverOppositeMatrixSeed_moment_le p hp hP μ hQ seed (m + 1)
  have hQ' : IsCompact (seedParam '' Q) := hQ.image P.continuous_seedParam
  obtain ⟨N₁, hmass, _, hInt, hLoc⟩ :=
    P.coverOppositeTwistedSection_localizes p hp hP seed μ hQ' (m + 1)
  obtain ⟨j, hj, hjLoc⟩ := ((eventually_ge_atTop (max Nmin (N₀ + 1))).and (hLoc ε hε)).exists
  let N := N₁ + j
  have hjN : j ≤ N := Nat.le_add_left _ _
  have hmin : Nmin ≤ N := (le_max_left _ _).trans (hj.trans hjN)
  have hsucc : N₀ + 1 ≤ N := (le_max_right _ _).trans (hj.trans hjN)
  have hNN₀ : N₀ ≤ N := (Nat.le_succ N₀).trans hsucc
  have hN : N ≠ 0 := (lt_of_lt_of_le (Nat.zero_lt_succ N₀) hsucc).ne'
  have hMass : 0 < mass N := hmass j
  let a := (mass N)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hMass.le
  obtain ⟨B, hB, δ, hδ, hError⟩ := P.exists_norm_integral_inner_oppositeDilation_sub_le (V := V)
  let A := B ^ (m + 1) * C * (a * M)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨N, hmin, hN, hMass, A, hA, δ, hδ, fun ν hν => ⟨?_, ?_⟩⟩
  · simp only [coverOppositeVectorMass, P.coverOppositeMatrixSeed_eq_twisted]
    exact hjLoc (seedParam ν) (mem_image_of_mem _ hν)
  intro s hs F v D hD hF hCov htest
  let vNorm := ‖v‖ + D
  have hvNorm : 0 ≤ vNorm := add_nonneg (norm_nonneg _) hD
  have htest' : ∀ Y : W, ‖P.coverOppositeMatrixTest p hp hP ν v Y - v 1‖ ≤
      (C * vNorm) * ‖Y‖ * (1 + ‖Y‖) ^ m :=
    hgrowth ν (hL₁ ν hν) v D hD htest
  let w := P.coverOppositeMatrixSeed p hp hP ν seed N
  let f (Y : W) := a • w Y
  have hw : Integrable w Λ := by
    change Integrable (fun Y : W => w Y) Λ
    simpa only [w, P.coverOppositeMatrixSeed_eq_twisted] using
      hInt j (seedParam ν) (mem_image_of_mem _ hν)
  have hf : Integrable f Λ := hw.smul a
  let weight (Y : W) := (1 + ‖Y‖) ^ (m + 1)
  have hmoment := hMoment N hNN₀ ν hν
  have hWeight : (fun Y : W => weight Y * ‖f Y‖) = fun Y => a * (weight Y * ‖w Y‖) := by
    funext Y
    simp only [f, norm_smul, Real.norm_of_nonneg ha, mul_left_comm]
  have hIntf : Integrable (fun Y : W => weight Y * ‖f Y‖) Λ := by
    rw [hWeight]
    exact hmoment.1.const_mul a
  have hMbound : ∫ Y : W, weight Y * ‖f Y‖ ∂Λ ≤ a * M := by
    rw [hWeight, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmoment.2 ha
  let ψ := P.coverOppositeMatrixTest p hp hP ν v
  have hψ := P.continuous_coverOppositeMatrixTest p hp hP ν v
  have hψ₀ : ψ 0 = v 1 := P.coverOppositeMatrixTest_zero p hp hP ν v
  have hcoef : P.coverNormalizedSplitMatrixCoefficient p hp hP μ F v N s =
      ∫ Y : W, inner ℂ (ψ (P.oppositeDilation s Y)) (f Y) ∂Λ := by
    rw [coverNormalizedSplitMatrixCoefficient,
      P.coverSplitMatrixCoefficient_localized_modular p hp hP ν μ η hσ F v hCov hr s seed hN hF,
      ← mul_assoc ((P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹)
        (P.coverSplitMatrixCoefficientScale p hp ν s),
      inv_mul_cancel₀ (P.coverSplitMatrixCoefficientScale_ne_zero p hp ν s), one_mul,
      ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun Y => ?_)
    have hscalar : a • w Y = (a : ℂ) • w Y :=
      @RCLike.real_smul_eq_coe_smul ℂ V _ _ _ _ _ a (w Y)
    simp only [f, hscalar, inner_smul_right, a, Complex.ofReal_inv, ψ, w]
  have hcontract :=
    (hError s hs m (C * vNorm) (mul_nonneg (zero_le_one.trans hC) hvNorm) ψ f Λ
      hψ hf hIntf (by simpa only [ψ, P.coverOppositeMatrixTest_zero] using htest')).2
  rw [← hcoef, hψ₀] at hcontract
  calc
    _ ≤ B ^ (m + 1) * Real.exp (-s * δ) * (C * vNorm) * ∫ Y, weight Y * ‖f Y‖ ∂Λ := by
      simpa only [coverOppositeVectorMass, f, integral_smul, a, w] using hcontract
    _ ≤ B ^ (m + 1) * Real.exp (-s * δ) * (C * vNorm) * (a * M) := by
      exact mul_le_mul_of_nonneg_left hMbound (by positivity)
    _ = _ := by dsimp [A, vNorm]; ring

include η hσ in
/-- A positive localization power with uniform vector mass and coefficient estimates. -/
theorem exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : 0 < ε) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ N : ℕ, N ≠ 0 ∧ 0 < mass N ∧ ∃ A ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ ν ∈ Q, ‖P.coverOppositeVectorMass p hp hP μ ν seed N - seed 1‖ < ε ∧
        ∀ (s : ℝ), 0 ≤ s → ∀ (F : P.inducedSmooth p σ ν) (v : C(K, V)) (D : ℝ), 0 ≤ D →
          (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
          (∀ (k : K) (u : P.coverM p),
            v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) u) =
              σ u⁻¹ (v k)) →
          (∀ Y : W, ‖Y‖ ≤ ρ → ‖v (c Y) - v 1‖ ≤ D * ‖Y‖) →
          ‖P.coverNormalizedSplitMatrixCoefficient p hp hP μ F v N s -
            inner ℂ (v 1) (P.coverOppositeVectorMass p hp hP μ ν seed N)‖ ≤
            A * Real.exp (-s * δ) * (‖v‖ + D) := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨N, _, hN⟩ :=
    P.exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le_with_lower_bound
      p hp hP μ η hσ hr hQ seed ρ hρ ε hε 0
  exact ⟨N, hN⟩

end Langlands.RealReductive.ParabolicPair
