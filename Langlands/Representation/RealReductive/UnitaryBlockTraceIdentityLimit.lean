import Langlands.Analysis.LocalizedDistributionPointMass
import Langlands.Representation.RealReductive.UnitaryBlockPlaneWaveBounds
import Langlands.Representation.RealReductive.UnitaryBlockPlaneWaveLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The trace-normalized unitary block identity limit -/

noncomputable section

open Filter FourierTransform Function Langlands.Analysis MeasureTheory Module Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions FourierTransform Matrix.Norms.Operator
  SchwartzMap Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

open private fourierCovector norm_fourierCovector from Langlands.Analysis.LocalizedDistributionFourier

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "M" => UnitaryProductBlockMatrices a
local notation "X" => UnitaryBlockAngles a
local notation "V" => EuclideanSpace ℝ (Fin (finrank ℝ M))
local notation "L" =>
  nhdsWithin (0 : X) (Set.ofPred fun x : X ↦ unitaryBlockLinearVandermonde a x ≠ 0)
local notation "Φ" F:max => unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p) F

private def blockEuclidean : M ≃L[ℝ] V := toEuclidean

private def blockFourierCovector (ξ : V) : M →L[ℝ] ℝ :=
  (fourierCovector ξ).comp (blockEuclidean a).toContinuousLinearMap

private def euclideanSupport (K : Compacts M) : Compacts V :=
  ⟨blockEuclidean a '' (K : Set M), K.isCompact.image (blockEuclidean a).continuous⟩

private def euclideanCutoff {K : Compacts M} (χ : 𝓓_{K}(M, ℂ)) :
    𝓓_{euclideanSupport a K}(V, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset
    (χ.contDiff.comp (blockEuclidean a).symm.toContinuousLinearMap.contDiff) (fun y hy ↦
      ⟨(blockEuclidean a).symm y, χ.support_subset hy, (blockEuclidean a).apply_symm_apply y⟩)

private theorem euclideanCutoff_apply {K : Compacts M} (χ : 𝓓_{K}(M, ℂ)) (Y : M) :
    euclideanCutoff a χ (blockEuclidean a Y) = χ Y := by
  change χ ((blockEuclidean a).symm (blockEuclidean a Y)) = χ Y
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Evaluate the angular jet of the weighted trace-normalized orbital integral of a cutoff plane wave. -/
def unitaryBlockFourierJet {K : Compacts M} (χ : 𝓓_{K}(M, ℂ)) {j : ℕ} (x : X)
    (v : Fin j → X) (ξ : V) : ℂ :=
  iteratedFDeriv ℝ j (Φ (fixedSupportPlaneWaveTest (blockFourierCovector a ξ) χ)) x v

private theorem compactFourierEvaluation_blockJet {K : Compacts M} (χ : 𝓓_{K}(M, ℂ))
    {j : ℕ} {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0) (v : Fin j → X) (ξ : V) :
    compactFourierEvaluation (subset_univ _)
      ((unitaryBlockOrbitalJet a p (unitaryBlockTraceHaar a p) hx v).comp
        (linearEquivalenceTestPullback (blockEuclidean a))) (euclideanCutoff a χ) ξ =
      unitaryBlockFourierJet a p χ x v ξ := by
  let e := blockEuclidean a
  have hw :
      linearEquivalenceTestPullback e (TestFunction.ofSupportedIn (subset_univ _)
        (fixedSupportPlaneWaveTest (fourierCovector ξ) (euclideanCutoff a χ))) =
      TestFunction.ofSupportedIn (subset_univ _)
        (fixedSupportPlaneWaveTest (blockFourierCovector a ξ) χ) := by
    ext Y
    simp [e, euclideanCutoff_apply, blockFourierCovector, planeWave]
  change unitaryBlockOrbitalJet a p (unitaryBlockTraceHaar a p) hx v
    (linearEquivalenceTestPullback e (TestFunction.ofSupportedIn (subset_univ _)
      (fixedSupportPlaneWaveTest (fourierCovector ξ) (euclideanCutoff a χ)))) = _
  rw [hw]
  rfl

private theorem continuous_fourierJet {K : Compacts M} (χ : 𝓓_{K}(M, ℂ))
    {j : ℕ} {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0) (v : Fin j → X) :
    Continuous (unitaryBlockFourierJet a p χ x v) := by
  have h := continuous_compactFourierEvaluation (subset_univ _)
    ((unitaryBlockOrbitalJet a p (unitaryBlockTraceHaar a p) hx v).comp
      (linearEquivalenceTestPullback (blockEuclidean a))) (euclideanCutoff a χ)
  rwa [show _ = unitaryBlockFourierJet a p χ x v from funext (compactFourierEvaluation_blockJet a p χ hx v)] at h

private theorem iteratedFDeriv_eq_integral {K : Compacts M} (χ : 𝓓_{K}(M, ℂ))
    (f : 𝓢(V, ℂ)) {F : M → ℂ} (hF : ∀ Y, χ Y * f (blockEuclidean a Y) = F Y)
    {j : ℕ} {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0) (v : Fin j → X) :
    iteratedFDeriv ℝ j (Φ F) x v =
      ∫ ξ : V, (𝓕 f) ξ * unitaryBlockFourierJet a p χ x v ξ := by
  let e := blockEuclidean a
  let T := unitaryBlockOrbitalJet a p (unitaryBlockTraceHaar a p) hx v
  let χ' := euclideanCutoff a χ
  have h := compactLocalizedDistribution_eq_integral_fourier (subset_univ _)
    (T.comp (linearEquivalenceTestPullback e)) χ' f
  change T (linearEquivalenceTestPullback e (TestFunction.ofSupportedIn (subset_univ _)
    (compactSchwartzTestMultiplier χ' f))) = _ at h
  have htest :
      (linearEquivalenceTestPullback e (TestFunction.ofSupportedIn (subset_univ _)
        (compactSchwartzTestMultiplier χ' f)) : M → ℂ) = F := by
    funext Y
    simpa [e, χ', compactSchwartzTestMultiplier_apply, euclideanCutoff_apply] using hF Y
  rw [unitaryBlockOrbitalJet_apply] at h
  simpa only [htest, e, T, χ', compactFourierEvaluation_blockJet] using h

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

private theorem integrable_schwartz_majorant {d : ℕ} (f : 𝓢(Euc d, ℂ)) (m : ℕ) (C : ℝ) :
    Integrable (fun ξ : Euc d ↦ ‖f ξ‖ * (C * (1 + ‖ξ‖) ^ m)) volume := by
  have h := integrable_finsetSum (Finset.range (m + 1)) (μ := (volume : Measure (Euc d)))
    (f := fun i ξ ↦ (‖ξ‖ ^ i * ‖f ξ‖) * (m.choose i : ℝ))
    (fun i _ ↦ (f.integrable_pow_mul volume i).mul_const _)
  have hpoly : Integrable (fun ξ : Euc d ↦ (1 + ‖ξ‖) ^ m * ‖f ξ‖) volume := by
    convert h using 1
    funext ξ
    rw [add_comm, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  convert hpoly.const_mul C using 1
  funext ξ
  ring

private theorem exists_uniform_fourierJet_bound
    {K : ∀ b : UnitaryBlockIndex a, Compacts (ProductMatrices PUnit (unitaryDiagonalBlockRank a b))}
    (χ : ∀ b, 𝓓_{K b}(ProductMatrices PUnit (unitaryDiagonalBlockRank a b), ℂ)) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ x in L, ∀ (v : Fin j → X) (ξ : V),
      ‖unitaryBlockFourierJet a p (unitaryBlockProductCutoff a χ) x v ξ‖ ≤
        (C * (1 + ‖ξ‖) ^ m) * ∏ i, ‖v i‖ := by
  obtain ⟨m, C, hC, hbound⟩ := exists_uniform_unitaryBlockProductPlaneWave_jet_bound a p χ j
  let D := 2 * Real.pi * ‖(blockEuclidean a).toContinuousLinearMap‖
  have hD : 0 ≤ D := by positivity
  have hn : ∀ ξ : V, ‖blockFourierCovector a ξ‖ ≤ D * ‖ξ‖ := by
    intro ξ
    calc
      _ ≤ ‖fourierCovector ξ‖ * ‖(blockEuclidean a).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by rw [norm_fourierCovector]; dsimp [D]; ring
  have hball : ∀ᶠ x in L, ∀ b, ‖unitaryBlockSingletonAngleEquiv a x b‖ ≤ 1 := by
    refine eventually_all.mpr fun b ↦ ?_
    have ht := (tendsto_nhdsWithin_iff.mp (tendsto_unitaryBlockSingletonAngleEquiv a b)).1
    have hb : ∀ᶠ x in L, unitaryBlockSingletonAngleEquiv a x b ∈ Metric.ball 0 1 :=
      ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    exact hb.mono fun x hx ↦ (show ‖unitaryBlockSingletonAngleEquiv a x b‖ < 1 by
      simpa only [Metric.mem_ball, dist_zero_right] using hx).le
  refine ⟨m, C * (1 + D) ^ m, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin
    (s := {x : X | unitaryBlockLinearVandermonde a x ≠ 0}), hball] with x hx hballx v ξ
  have hscale : 1 + ‖blockFourierCovector a ξ‖ ≤ (1 + D) * (1 + ‖ξ‖) := calc
    _ ≤ 1 + D * ‖ξ‖ := by gcongr; exact hn ξ
    _ ≤ _ := by nlinarith [norm_nonneg ξ]
  let T := iteratedFDeriv ℝ j
    (Φ (fixedSupportPlaneWaveTest (blockFourierCovector a ξ) (unitaryBlockProductCutoff a χ))) x
  change ‖T v‖ ≤ _
  calc
    _ ≤ ‖T‖ * ∏ i, ‖v i‖ := T.le_opNorm v
    _ ≤ (C * (1 + ‖blockFourierCovector a ξ‖) ^ m) * ∏ i, ‖v i‖ :=
      mul_le_mul_of_nonneg_right (hbound _ x hx hballx) (by positivity)
    _ ≤ (C * ((1 + D) * (1 + ‖ξ‖)) ^ m) * ∏ i, ‖v i‖ := by gcongr
    _ = _ := by simp only [mul_pow, mul_assoc]

variable [DecidableEq ι]

/-- Every fixed-order regular jet is bounded near zero, and the full
collision derivative tends to the product trace coefficient times evaluation at zero. -/
theorem unitaryBlockTraceOrbital_identityLimit {F : M → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    (∀ j : ℕ, IsBoundedUnder (· ≤ ·) L (fun x ↦ ‖iteratedFDeriv ℝ j (Φ F) x‖)) ∧
      Tendsto (unitaryBlockCollisionDerivative a (Φ F)) L
        (𝓝 (unitaryBlockTraceCollisionMass a p * F 0)) := by
  let S : Compacts M := ⟨tsupport F, hS⟩
  obtain ⟨K, χ, hχ⟩ := exists_unitaryBlockProductCutoff a S
  let u := unitaryBlockProductCutoff a χ
  let e := blockEuclidean a
  let f : 𝓢(V, ℂ) := (hS.comp_homeomorph e.symm.toHomeomorph).toSchwartzMap
    (hF.comp e.symm.toContinuousLinearMap.contDiff)
  have hf (Y : M) : f (e Y) = F Y := by
    change F (e.symm (e Y)) = F Y
    rw [e.symm_apply_apply]
  have hcut (Y : M) : u Y * f (e Y) = F Y := by
    rw [hf]
    by_cases hY : Y ∈ (S : Set M)
    · rw [show u Y = 1 by
        simp only [u, unitaryBlockProductCutoff_apply, hχ Y (mem_insert_of_mem _ hY),
          Finset.prod_const_one], one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hY, mul_zero]
  have hzero (b : UnitaryBlockIndex a) : χ b 0 = 1 := by
    simpa only [map_zero, Pi.zero_apply] using hχ 0 (mem_insert _ _) b
  have hreconstruct {j : ℕ} {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0) (v : Fin j → X) :
      iteratedFDeriv ℝ j (Φ F) x v = ∫ ξ : V, (𝓕 f) ξ * unitaryBlockFourierJet a p u x v ξ :=
    iteratedFDeriv_eq_integral a p u f hcut hx v
  have hregular : ∀ᶠ x in L, unitaryBlockLinearVandermonde a x ≠ 0 := eventually_mem_nhdsWithin
  constructor
  · intro j
    obtain ⟨m, C, hC, hbound⟩ := exists_uniform_fourierJet_bound a p χ j
    let bnd (ξ : V) := ‖(𝓕 f) ξ‖ * (C * (1 + ‖ξ‖) ^ m)
    have hbnd : Integrable bnd volume := integrable_schwartz_majorant (𝓕 f) m C
    have hnonneg : 0 ≤ ∫ ξ, bnd ξ := integral_nonneg fun ξ ↦ by dsimp [bnd]; positivity
    refine ⟨∫ ξ, bnd ξ, eventually_map.mpr ?_⟩
    filter_upwards [hregular, hbound] with x hx hb
    refine ContinuousMultilinearMap.opNorm_le_bound hnonneg fun v ↦ ?_
    rw [hreconstruct hx v, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hbnd.mul_const _)
    filter_upwards with ξ
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb v ξ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  · let J := Fintype.card (UnitaryBlockPositiveRoots a)
    let v : Fin J → X := fun j ↦
      unitaryBlockRootDirection a ((Fintype.equivFin (UnitaryBlockPositiveRoots a)).symm j)
    obtain ⟨m, C, _, hbound⟩ := exists_uniform_fourierJet_bound a p χ J
    let bnd (ξ : V) := ‖(𝓕 f) ξ‖ * (C * (1 + ‖ξ‖) ^ m) * ∏ i, ‖v i‖
    have hbnd : Integrable bnd volume := (integrable_schwartz_majorant (𝓕 f) m C).mul_const _
    have hlim : Tendsto (fun x ↦ ∫ ξ : V, (𝓕 f) ξ * unitaryBlockFourierJet a p u x v ξ) L
        (𝓝 (∫ ξ : V, (𝓕 f) ξ * unitaryBlockTraceCollisionMass a p)) := by
      refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbnd ?_
      · filter_upwards [hregular] with x hx
        exact ((𝓕 f).continuous.mul (continuous_fourierJet a p u hx v)).aestronglyMeasurable
      · filter_upwards [hbound] with x hx
        filter_upwards with ξ
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hx v ξ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
      · filter_upwards with ξ
        exact tendsto_const_nhds.mul
          (tendsto_unitaryBlockCollisionDerivative_planeWave a p χ hzero (blockFourierCovector a ξ))
    have hinv : (∫ ξ : V, (𝓕 f) ξ) = F 0 := by
      have hpair : (𝓕⁻ (𝓕 f : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = f := fourierInv_fourier_eq f
      have h := congrArg (fun g : 𝓢(V, ℂ) ↦ g 0) hpair
      change (𝓕⁻ (𝓕 f) : 𝓢(V, ℂ)) 0 = f 0 at h
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
      have hf0 : f 0 = F 0 := by simpa only [map_zero] using hf 0
      simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_smul, hf0] using h
    rw [integral_mul_const, hinv, mul_comm] at hlim
    exact hlim.congr' (hregular.mono fun x hx ↦ (hreconstruct hx v).symm)

end Langlands.RealReductive
