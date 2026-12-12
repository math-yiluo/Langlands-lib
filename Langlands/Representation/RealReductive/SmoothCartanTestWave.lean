import Langlands.Representation.Archimedean.DixmierMalliavin
import Langlands.Representation.RealReductive.CartanTestWaveCovariance
import Langlands.Representation.RealReductive.LeftConvolutionL2Average

/-! # The shifted Cartan wave average on smooth test functions -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsInvInvariant]

local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ

omit [μ.Regular] [μ.IsInvInvariant] in
private theorem exists_sum_test_convolution (f : R.smoothTestFunctions) :
    ∃ (n : ℕ) (κ ψ : Fin n → R.smoothTestFunctions),
      (f : G → ℂ) = ∑ i, Langlands.Hecke.convolutionIntegral μ (κ i : G → ℂ) (ψ i : G → ℂ) := by
  let e := R.rangeEquiv
  let K := R.toUnits.range
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : ChartedSpace R.lieAlgebra K := R.rangeChartedSpace
  let ν : Measure K := μ.map e
  let : ν.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e
  let f' := (f : G → ℂ) ∘ e.symm
  have hf' : ContMDiff I 𝓘(ℝ, ℂ) ∞ f' := f.2.1.comp (R.contMDiff_rangeEquiv_and_symm ∞).2
  have hf'c : HasCompactSupport f' := f.2.2.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨n, κ, ψ, hκψ, hf⟩ := R.isExpLieAlgebra.exists_eq_sum_convolutionIntegral ν
    (U := univ) univ_mem f' hf' hf'c
  let κG (i : Fin n) : R.smoothTestFunctions :=
    ⟨κ i ∘ e, (hκψ i).1.comp (R.contMDiff_rangeEquiv_and_symm ∞).1,
      (hκψ i).2.1.comp_homeomorph e.toHomeomorph⟩
  have hψc (i : Fin n) : HasCompactSupport (ψ i) :=
    hf'c.of_isClosed_subset (isClosed_tsupport _) (hκψ i).2.2.2.2
  let ψG (i : Fin n) : R.smoothTestFunctions :=
    ⟨ψ i ∘ e, (hκψ i).2.2.2.1.comp (R.contMDiff_rangeEquiv_and_symm ∞).1,
      (hψc i).comp_homeomorph e.toHomeomorph⟩
  refine ⟨n, κG, ψG, ?_⟩
  funext x
  have hx : (f : G → ℂ) x = f' (e x) := congrArg (f : G → ℂ) (e.symm_apply_apply x).symm
  rw [hx, hf, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Langlands.Hecke.convolutionIntegral_comp_continuousMulEquiv e μ (κ i) (ψ i) x).symm

omit [μ.Regular] [μ.IsInvInvariant] in
private theorem ae_zero_off_tsupport_smoothTestToL2 (f : R.smoothTestFunctions) :
    ∀ᵐ g ∂μ, g ∉ tsupport (f : G → ℂ) → (j f) g = 0 := by
  filter_upwards [R.smoothTestToL2_ae_eq μ f] with g hfg hg
  rw [hfg]
  exact image_eq_zero_of_notMem_tsupport hg

private theorem exists_sum_leftConvolutionL2Average (f : R.smoothTestFunctions) :
    ∃ (n : ℕ) (κ ψ : Fin n → R.smoothTestFunctions),
      j f = ∑ i, R.leftConvolutionL2Average μ (κ i) (j (ψ i)) := by
  obtain ⟨n, κ, ψ, hf⟩ := R.exists_sum_test_convolution μ f
  have hrep (i : Fin n) := R.leftConvolutionL2Average_eq_smoothTestToL2 μ (κ i) (j (ψ i))
    (ψ i).2.2.isCompact (R.ae_zero_off_tsupport_smoothTestToL2 μ (ψ i))
  choose φ hφ ha using hrep
  have hφval (i : Fin n) (x : G) : (φ i : G → ℂ) x =
      Langlands.Hecke.convolutionIntegral μ (κ i : G → ℂ) (ψ i : G → ℂ) x := by
    rw [hφ, R.smoothLeftConvolutionL2_eq_leftOrbitIntegral, Langlands.Hecke.convolutionIntegral]
    apply integral_congr_ae
    have hp : MeasurePreserving (fun g : G => g⁻¹ * x) μ μ := by
      simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
        (Measure.measurePreserving_inv μ).comp (measurePreserving_mul_left μ x⁻¹)
    filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp (R.smoothTestToL2_ae_eq μ (ψ i))]
      with g hg
    exact congrArg ((κ i : G → ℂ) g * ·) hg
  refine ⟨n, κ, ψ, ?_⟩
  have hf' : f = ∑ i, φ i := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simpa only [Finset.sum_apply, hφval] using congrFun hf x
  simp_rw [ha, ← map_sum, ← hf']

/-- A bounded operator commuting with left translation and sending smooth,
compactly supported input to compactly supported classes preserves the smooth test domain. -/
theorem exists_smoothTest_of_compact_leftEquivariant (T : H →L[ℂ] H)
    (hT : ∀ g v, T (leftTranslateL2 μ g v) = leftTranslateL2 μ g (T v))
    (hK : ∀ f : R.smoothTestFunctions, ∃ K : Set G, IsCompact K ∧
      ∀ᵐ g ∂μ, g ∉ K → T (j f) g = 0) (f : R.smoothTestFunctions) :
    ∃ ψ : R.smoothTestFunctions, j ψ = T (j f) := by
  obtain ⟨n, κ, ψ, hf⟩ := R.exists_sum_leftConvolutionL2Average μ f
  have hrep (i : Fin n) : ∃ w : R.smoothTestFunctions,
      R.leftConvolutionL2Average μ (κ i) (T (j (ψ i))) = j w := by
    obtain ⟨K, hKc, hψ⟩ := hK (ψ i)
    obtain ⟨w, _, hrep⟩ :=
      R.leftConvolutionL2Average_eq_smoothTestToL2 μ (κ i) _ hKc hψ
    exact ⟨w, hrep⟩
  choose w hw using hrep
  refine ⟨∑ i, w i, ?_⟩
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.map_leftConvolutionL2Average μ T hT, hw]

namespace CasimirForm

variable {R} (B : R.CasimirForm) [μ.IsMulRightInvariant]

theorem exists_smoothTest_eq_cartanTestWaveAverage (b : ℝ) {a : ℝ → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (f : R.smoothTestFunctions) :
    ∃ ψ : R.smoothTestFunctions, j ψ = B.cartanTestWaveAverage μ b a ha hc (j f) := by
  let T := B.cartanTestWaveAverage μ b a ha hc
  apply R.exists_smoothTest_of_compact_leftEquivariant μ T
  · intro g v
    exact DFunLike.congr_fun (B.cartanTestWaveAverage_commute_leftTranslate μ g b ha hc).eq v
  · intro x
    obtain ⟨r, hr, hxr⟩ := B.exists_cartanTube_contains_isCompact x.2.2.isCompact
    obtain ⟨t, ht⟩ := hc.isCompact.isBounded.exists_norm_le
    let t' := max t 0
    have ht' : 0 ≤ t' := le_max_right _ _
    refine ⟨R.cartanTube B (r + t'), B.isCompact_cartanTube _, ?_⟩
    apply (B.mem_cartanTubeL2_iff μ (add_nonneg hr ht')).1
      (B.average_smoothTestToL2_mem_cartanTubeL2 μ hr ht' x hxr b ha hc fun s hs => ?_)
    exact ((Real.norm_eq_abs s) ▸ ht s (subset_tsupport _ hs)).trans (le_max_left _ _)

/-- The shifted wave average as a linear endomorphism of the smooth test functions. -/
def cartanTestWaveAverageOnTests (b : ℝ) (a : ℝ → ℂ) (ha : Continuous a)
    (hc : HasCompactSupport a) : Module.End ℂ R.smoothTestFunctions :=
  (R.smoothTestL2Equiv μ).symm.toLinearMap.comp
    (((B.cartanTestWaveAverage μ b a ha hc).toLinearMap.comp j).codRestrict (j).range
      fun x => B.exists_smoothTest_eq_cartanTestWaveAverage μ b ha hc x)

@[simp]
theorem smoothTestToL2_cartanTestWaveAverageOnTests (b : ℝ) (a : ℝ → ℂ)
    (ha : Continuous a) (hc : HasCompactSupport a) (f : R.smoothTestFunctions) :
    j (B.cartanTestWaveAverageOnTests μ b a ha hc f) =
      B.cartanTestWaveAverage μ b a ha hc (j f) := by
  let v : (j).range := ⟨B.cartanTestWaveAverage μ b a ha hc (j f),
    B.exists_smoothTest_eq_cartanTestWaveAverage μ b ha hc f⟩
  exact congrArg Subtype.val ((R.smoothTestL2Equiv μ).apply_symm_apply v)

/-- The pointwise representative has the same Cartan support bound as its `L²` class. -/
theorem tsupport_cartanTestWaveAverageOnTests_subset {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (f : R.smoothTestFunctions) (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r)
    (b : ℝ) {a : ℝ → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hat : ∀ s, a s ≠ 0 → |s| ≤ t) :
    tsupport (B.cartanTestWaveAverageOnTests μ b a ha hc f : G → ℂ) ⊆
      R.cartanTube B (r + t) := by
  let := R.t2Space
  let ψ := B.cartanTestWaveAverageOnTests μ b a ha hc f
  let K := R.cartanTube B (r + t)
  have hK : IsClosed K := (B.isCompact_cartanTube _).isClosed
  have hw : j ψ ∈ B.cartanTubeL2 μ (r + t) := by
    rw [show j ψ = B.cartanTestWaveAverage μ b a ha hc (j f) from
      B.smoothTestToL2_cartanTestWaveAverageOnTests μ b a ha hc f]
    exact B.average_smoothTestToL2_mem_cartanTubeL2 μ hr ht f hf b ha hc hat
  have hw' := (B.mem_cartanTubeL2_iff μ (add_nonneg hr ht)).1 hw
  have hae : (ψ : G → ℂ) =ᵐ[μ.restrict Kᶜ] 0 := by
    apply (ae_restrict_iff' hK.isOpen_compl.measurableSet).2
    filter_upwards [hw', R.smoothTestToL2_ae_eq μ ψ] with g hgz hψg hg
    exact hψg.symm.trans (hgz hg)
  have hzero := Measure.eqOn_open_of_ae_eq hae hK.isOpen_compl ψ.2.1.continuous.continuousOn
    continuousOn_const
  apply closure_minimal _ hK
  intro g hg
  by_contra hnot
  exact hg (hzero hnot)

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
