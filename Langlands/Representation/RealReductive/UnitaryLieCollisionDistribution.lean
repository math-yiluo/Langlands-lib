import Langlands.Analysis.CompactTestCompleteness
import Langlands.Representation.RealReductive.UnitaryLieCollisionValues
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# The Lie orbital collision value as a distribution
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
private abbrev MatrixCompacts (ι : Type*) [Fintype ι] (n : ℕ) :=
  @Compacts (ProductMatrices ι n) inferInstance
local notation "D" => collisionDerivative ι n (0 : Angles)

open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial
open private iteratedFDeriv_unitaryLieTorusOrbitGroupIntegral from
  Langlands.Representation.RealReductive.UnitaryLieQuadraticRadial
open private injective_imaginaryDiagonal from
  Langlands.Representation.RealReductive.UnitaryLieOrbitalGerms

private theorem exists_norm_iteratedFDeriv_torusOrbit_le (μ : Measure G) [IsHaarMeasure μ]
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) (K : MatrixCompacts ι n) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : 𝓓_{K}(A, ℂ),
      ‖iteratedFDeriv ℝ j (unitaryLieTorusOrbitGroupIntegral μ F) θ‖ ≤
        C * ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K j F := by
  let d (i : ι) (k : Fin n) : ℂ := (θ (i, k) : ℂ) * Complex.I
  let L : Angles →L[ℝ] A := (torusAngleMap ι n).toContinuousLinearMap
  let T (g : G) := unitaryLieMatrixConjugation g
  let X := L θ
  have hd : ∀ i, Injective (d i) := injective_imaginaryDiagonal hθ
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨S, hS, hnear⟩ := exists_compact_unitaryLieMatrixConjugators (p := p) d hd r
  have hS' : ∀ g : G, ‖T g X‖ ≤ r → g ∈ S := hnear.self_of_nhds
  let U := unitaryMatrices ι n p
  let b (g : G) := ‖U g⁻¹‖ * ‖U g‖
  have hU : Continuous U := isClosedEmbedding_unitaryMatrices.continuous
  have hb : Continuous b := (hU.comp continuous_inv).norm.mul hU.norm
  have hT (g : G) : ‖T g‖ ≤ b g := by
    refine (T g).opNorm_le_bound (by positivity) fun Y => ?_
    change ‖U g⁻¹ * Y * U g‖ ≤ ‖U g⁻¹‖ * ‖U g‖ * ‖Y‖
    calc
      _ ≤ ‖U g⁻¹ * Y‖ * ‖U g‖ := norm_mul_le _ _
      _ ≤ (‖U g⁻¹‖ * ‖Y‖) * ‖U g‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := mul_right_comm _ _ _
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hb.continuousOn
  let B := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B ^ j * μ.real S * ‖L‖ ^ j, by positivity, fun F => ?_⟩
  have hchain : iteratedFDeriv ℝ j (unitaryLieTorusOrbitGroupIntegral μ F) θ =
      ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDeriv ℝ j (unitaryLieMatrixOrbitGroupIntegral μ F) X) (fun _ => L) := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact iteratedFDeriv_unitaryLieTorusOrbitGroupIntegral μ F.contDiff F.hasCompactSupport θ hθ j v
  let H (g : G) := iteratedFDeriv ℝ j ((F : A → ℂ) ∘ T g) X
  have hzero (g : G) (hg : g ∉ S) : H g = 0 := by
    have hnot : T g X ∉ tsupport (F : A → ℂ) := fun h =>
      hg (hS' g (hr _ (F.tsupport_subset h)))
    have hloc : ((F : A → ℂ) ∘ T g) =ᶠ[𝓝 X] 0 := by
      have havoid : ∀ᶠ Y in 𝓝 X, T g Y ∉ tsupport (F : A → ℂ) :=
        (T g).continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport (F : A → ℂ)).isOpen_compl.mem_nhds hnot)
      filter_upwards [havoid] with Y hY
      change F (T g Y) = 0
      exact image_eq_zero_of_notMem_tsupport hY
    exact (hloc.iteratedFDeriv ℝ j).eq_of_nhds.trans (by simp)
  let P := ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K j F
  have hpoint (g : G) (hg : g ∈ S) : ‖H g‖ ≤ P * B ^ j := by
    have hcomp := (T g).iteratedFDeriv_comp_right F.contDiff X (i := j) (by simp)
    change ‖iteratedFDeriv ℝ j ((F : A → ℂ) ∘ T g) X‖ ≤ P * B ^ j
    rw [hcomp]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (F : A → ℂ) (T g X)‖ * ‖T g‖ ^ j := by
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j (F : A → ℂ) (T g X)) (fun _ => T g)
      _ ≤ P * B ^ j := mul_le_mul
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
        (pow_le_pow_left₀ (norm_nonneg _) ((hT g).trans
          ((le_abs_self (b g)).trans ((hM g hg).trans (le_max_right _ _)))) _)
        (by positivity) (by positivity)
  have hintegral :
      iteratedFDeriv ℝ j (unitaryLieMatrixOrbitGroupIntegral μ F) X = ∫ g, H g ∂μ :=
    (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral
      μ F.contDiff F.hasCompactSupport d hd).2 j
  rw [hchain, hintegral]
  calc
    _ ≤ ‖∫ g, H g ∂μ‖ * ‖L‖ ^ j := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (∫ g, H g ∂μ) (fun _ => L)
    _ = ‖∫ g in S, H g ∂μ‖ * ‖L‖ ^ j := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ ≤ (P * B ^ j * μ.real S) * ‖L‖ ^ j :=
      mul_le_mul_of_nonneg_right
        (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hpoint) (by positivity)
    _ = _ := by ring

private theorem exists_norm_iteratedFDeriv_weightedLieOrbital_le
    (μ : Measure G) [IsHaarMeasure μ] {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles)
    (K : MatrixCompacts ι n) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : 𝓓_{K}(A, ℂ),
      ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ‖ ≤
        C * ((Finset.range (j + 1)).sup (ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K)) F := by
  let V := unitaryLieVandermonde (ι := ι) (n := n)
  choose C hC hbound using fun k => exists_norm_iteratedFDeriv_torusOrbit_le μ hθ K k
  let c (i : ℕ) := (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i V θ‖ * C (j - i)
  refine ⟨∑ i ∈ Finset.range (j + 1), c i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hC (j - i)), fun F => ?_⟩
  let I := unitaryLieTorusOrbitGroupIntegral μ (F : A → ℂ)
  let P := ((Finset.range (j + 1)).sup (ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K)) F
  let d (i : ι) (k : Fin n) : ℂ := (θ (i, k) : ℂ) * Complex.I
  let L : Angles →L[ℝ] A := (torusAngleMap ι n).toContinuousLinearMap
  have hMatrix : ContDiffAt ℝ ∞ (unitaryLieMatrixOrbitGroupIntegral μ F) (L θ) :=
    (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral
      μ F.contDiff F.hasCompactSupport d (injective_imaginaryDiagonal hθ)).1
  have hI : ContDiffAt ℝ ∞ I θ :=
    hMatrix.comp θ L.contDiff.contDiffAt
  obtain ⟨s₀, hs₀, hIs₀⟩ := hI.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨s, hss₀, ho, hθs⟩ := mem_nhds_iff.mp hs₀
  have hV : ContDiffOn ℝ (j : ℕ∞ω) V s := (contDiff_lieVandermonde.of_le (by simp)).contDiffOn
  have hprod := norm_iteratedFDerivWithin_mul_le hV
    (hIs₀.mono hss₀) ho.uniqueDiffOn hθs (n := j) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ ho hθs] at hprod
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i V θ‖ * ‖iteratedFDeriv ℝ (j - i) I θ‖ := hprod
    _ ≤ ∑ i ∈ Finset.range (j + 1), c i * P := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [c, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (hbound (j - i) F).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))) F)
        (hC (j - i)))
    _ = _ := (Finset.sum_mul ..).symm

private def unitaryWeightedLieOrbitalJetLinear (μ : Measure G) [IsHaarMeasure μ]
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) {j : ℕ} (v : Fin j → Angles) :
    Tests →ₗ[ℂ] ℂ := by
  let W (F : Tests) := unitaryWeightedLieOrbital μ (F : A → ℂ)
  have hW (F : Tests) : ContDiffAt ℝ ∞ (W F) θ :=
    contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hθ
  refine ⟨⟨fun F => iteratedFDeriv ℝ j (W F) θ v, fun F H => ?_⟩, fun c F => ?_⟩
  · have hadd := (unitaryWeightedLieOrbitalGerm μ θ hθ).map_add F H
    change SmoothComplexGerm.ofFun (hW (F + H)) =
      SmoothComplexGerm.ofFun (hW F) + SmoothComplexGerm.ofFun (hW H) at hadd
    rw [← SmoothComplexGerm.ofFun_add] at hadd
    have he : W (F + H) =ᶠ[𝓝 θ] W F + W H := (SmoothComplexGerm.ofFun_eq_iff _ _).mp hadd
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_add_apply ((hW F).of_le (by simp)) ((hW H).of_le (by simp))]
    rfl
  · have hc : ContDiffAt ℝ ∞ (fun _ : Angles => c) θ := contDiffAt_const
    have hsmul := (unitaryWeightedLieOrbitalGerm μ θ hθ).map_smul c F
    change SmoothComplexGerm.ofFun (hW (c • F)) =
      c • SmoothComplexGerm.ofFun (hW F) at hsmul
    rw [Algebra.smul_def, ← SmoothComplexGerm.ofFun_const, ← SmoothComplexGerm.ofFun_mul] at hsmul
    have he : W (c • F) =ᶠ[𝓝 θ] c • W F :=
      (SmoothComplexGerm.ofFun_eq_iff _ _).mp hsmul
    change iteratedFDeriv ℝ j (W (c • F)) θ v = c • iteratedFDeriv ℝ j (W F) θ v
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_const_smul_apply ((hW F).of_le (by simp))]
    rfl

private def unitaryWeightedLieOrbitalJetFixedSupport (μ : Measure G) [IsHaarMeasure μ]
    {θ : Angles} (hθ : θ ∈ unitaryLieRegularAngles) {j : ℕ} (v : Fin j → Angles)
    (K : MatrixCompacts ι n) : 𝓓_{K}(A, ℂ) →L[ℂ] ℂ := by
  let J := (unitaryWeightedLieOrbitalJetLinear μ hθ v).comp
    (TestFunction.ofSupportedInCLM ℂ (K := K) (Ω := ⊤) (by simp)).toLinearMap
  refine ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ J (map_add J) (map_smul J) ?_
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_weightedLieOrbital_le μ hθ K j
  refine ⟨Finset.range (j + 1), C * ∏ i, ‖v i‖, by positivity, fun F => ?_⟩
  calc
    ‖J F‖ ≤ ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ‖ * ∏ i, ‖v i‖ :=
      ContinuousMultilinearMap.le_opNorm _ v
    _ ≤ (C * ((Finset.range (j + 1)).sup (ContDiffMapSupportedIn.seminorm ℂ A ℂ ⊤ K)) F) *
        ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_right (hbound F) (by positivity)
    _ = _ := by ring

private def unitaryLieChamberCollisionFixedSupport (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (K : MatrixCompacts ι n) : 𝓓_{K}(A, ℂ) →L[ℂ] ℂ := by
  let m := (collisionRoots ι n (0 : Angles)).card
  let v (i : Fin m) := rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm i)
  let J (θ : Angles) : 𝓓_{K}(A, ℂ) →L[ℂ] ℂ :=
    if hθ : θ ∈ unitaryLieRegularAngles then unitaryWeightedLieOrbitalJetFixedSupport μ hθ v K
    else 0
  have h (F : 𝓓_{K}(A, ℂ)) :
      Tendsto (fun θ => J θ F) (𝓝[unitaryLieAngleChamber w] (0 : Angles))
        (𝓝 (unitaryLieChamberCollisionValue μ (F : A → ℂ) w)) := by
    apply (tendsto_unitaryLieChamberCollisionValue μ F.contDiff F.hasCompactSupport w).congr'
    filter_upwards [eventually_mem_nhdsWithin] with θ hθ
    simp only [J, dite_eq_left (unitaryLieAngleChamber_subset_regular w hθ)]
    rfl
  letI : BaireSpace 𝓓_{K}(A, ℂ) := baireSpace_compactSmoothTests K
  letI : NeBot (𝓝[unitaryLieAngleChamber w] (0 : Angles)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  exact continuousLinearMapOfTendsto J (tendsto_pi_nhds.mpr h)

/-- The collision derivative limit through an ordered chamber gives a continuous
complex-linear functional on the smooth compactly supported matrix tests. -/
def unitaryLieChamberCollisionDistribution (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) : Tests →L[ℂ] ℂ :=
  TestFunction.limitCLM ℂ (fun F => unitaryLieChamberCollisionValue μ (F : A → ℂ) w)
    (fun K _ => unitaryLieChamberCollisionFixedSupport μ w K) (fun _ _ _ => rfl)

@[simp]
theorem unitaryLieChamberCollisionDistribution_apply (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (F : Tests) :
    unitaryLieChamberCollisionDistribution μ w F = unitaryLieChamberCollisionValue μ F w := rfl

end

end Langlands.RealReductive
