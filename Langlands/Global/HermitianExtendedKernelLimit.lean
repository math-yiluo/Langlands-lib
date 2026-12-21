import Langlands.Global.HermitianExtendedChartLimit
import Langlands.Global.HermitianExtendedCutoff
import Langlands.Global.ChartKernelExtension
import Langlands.Global.RealUnitCutoff
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Removing the real unit restriction from the plane kernel limit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter _root_.Topology
variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "μ₀" => planeHaar e
local notation "Q" => adelicPlanePhase θ c

/-- The errors are bounded in norm by the real parts of integrable tests
which vanish in the limit under both integral and phase series domination. -/
def HasPlaneErrorMajorant (f : Z → ℂ) (u : ℕ → Z → ℂ) : Prop :=
  ∃ g : ℕ → Z → ℂ, (∀ n, Integrable (g n) μ₀) ∧ (∀ n z, ‖f z - u n z‖ ≤ (g n z).re) ∧
    (∀ᵐ z ∂μ₀, Tendsto (fun n => g n z) atTop (𝓝 0)) ∧
    (∃ h : Z → ℝ, Integrable h μ₀ ∧ ∀ n z, ‖g n z‖ ≤ h z) ∧
    ∃ C : symmetricFrequency θ → ℝ, Summable C ∧ ∀ n t, ‖planePhaseIntegral e θ c (g n) t‖ ≤ C t

private theorem phase_series_tendsto_zero (g : ℕ → Z → ℂ) (hi : ∀ n, Integrable (g n) μ₀)
    (ht : ∀ᵐ z ∂μ₀, Tendsto (fun n => g n z) atTop (𝓝 0))
    {h : Z → ℝ} (hh : Integrable h μ₀) (hb : ∀ n z, ‖g n z‖ ≤ h z)
    {C : symmetricFrequency θ → ℝ} (hs : Summable C)
    (hc : ∀ n t, ‖planePhaseIntegral e θ c (g n) t‖ ≤ C t) :
    Tendsto (fun n => phaseIntegralSeries μ₀ Q (g n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ∫ z, g n z ∂μ₀) atTop (𝓝 (∫ _z : Z, (0 : ℂ) ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence h (fun n => (hi n).aestronglyMeasurable) hh
      (fun n => ae_of_all _ (hb n)) ht
  have h1 (t : symmetricFrequency θ) : Tendsto (fun n => planePhaseIntegral e θ c (g n) t)
      atTop (𝓝 (0 : ℂ)) := by
    let p := fun z => (((Q t z)⁻¹ : Circle) : ℂ)
    have hp : Continuous p := continuous_subtype_val.comp (continuous_adelicPlanePhase θ c t).inv
    rw [← integral_zero Z ℂ (μ := μ₀)]
    apply tendsto_integral_of_dominated_convergence h
      (fun n => (hi n).aestronglyMeasurable.mul hp.aestronglyMeasurable) hh
    · exact fun n => ae_of_all _ fun z => by simpa [p] using hb n z
    · filter_upwards [ht] with z hz using by simpa using hz.mul_const (p z)
  have h2 := tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℂ)) hs h1
    (Eventually.of_forall hc)
  simpa only [integral_zero, tsum_zero, add_zero, phaseIntegralSeries, planePhaseIntegral] using h0.add h2

section Error
variable [Nontrivial D] (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hd in
theorem HasPlaneErrorMajorant.kernelError {J : Type*} {l : Filter J}
    {k : J → RowVector ℚ r → ℂ} (hk : IsLevelApproximation l k)
    {f : Z → ℂ} {u : ℕ → Z → ℂ} (he : HasPlaneErrorMajorant e θ c f u) :
    HasVanishingKernelError μ₀ l (fun i => planeKernelWeight θ c b (k i)) f u := by
  obtain ⟨g, hi, hdom, ht, ⟨h, hh, hb⟩, C, hs, hc⟩ := he
  let v := fun n i z => g n z * planeKernelWeight θ c b (absLevelKernel (k i)) z
  have hv (n i) : Integrable (v n i) μ₀ := integrable_planeKernelWeight_mul e θ c b _
    (hk.abs.1 i).1 (hk.abs.1 i).2.1 _ (hi n)
  refine ⟨fun n i z => (v n i z).re, fun n i => (hv n i).re, fun n i z => ?_,
    fun n => (phaseIntegralSeries μ₀ Q (g n)).re, ?_, fun n => ?_⟩
  · have him : (planeKernelWeight θ c b (absLevelKernel (k i)) z).im = 0 := by
      unfold planeKernelWeight periodization absLevelKernel
      rw [← Complex.ofReal_tsum, Complex.ofReal_im]
    dsimp only [v]
    rw [norm_mul, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_le_mul (hdom n z) (norm_periodization_le_absLevelKernel _ (hk.1 i).1
      (hk.1 i).2.1 _) (norm_nonneg _) ((norm_nonneg _).trans (hdom n z))
  · exact (Complex.continuous_re.continuousAt.tendsto.comp
      (phase_series_tendsto_zero e θ c g hi ht hh hb hs hc))
  · have hs' := Summable.of_norm_bounded hs (hc n)
    have hl := tendsto_planeKernelIntegral e θ c b hd (g n) (hi n) hs' hk.abs
    refine (Complex.continuous_re.continuousAt.tendsto.comp hl).congr fun i => ?_
    exact (integral_re (hv n i)).symm

include hd in
/-- A compact-test limit inside a chart extends to every compact test if
the chart cutoffs have summably dominated phase errors. -/
theorem isPlaneKernelLimit_of_chart (S : Set Z) (ξ : Measure Z) (m : ℂ)
    {k : LevelNeighborhood r → RowVector ℚ r → ℂ} (hk : IsLevelApproximation atBot k)
    (hl : ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ S →
      Integrable f ξ ∧ Tendsto (fun i => m * planeKernelIntegral e θ c b f (k i)) atBot
        (𝓝 (∫ x, f x ∂ξ)))
    (ha : ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → ∃ u : ℕ → Z → ℂ,
      (∀ n, Continuous (u n) ∧ HasCompactSupport (u n) ∧ tsupport (u n) ⊆ S) ∧
      (∀ z, u 0 z = 0) ∧ (∀ n z, ‖u n z‖ ≤ ‖f z‖) ∧
      (∀ᵐ z ∂ξ, Tendsto (fun n => u n z) atTop (𝓝 (f z))) ∧ HasPlaneErrorMajorant e θ c f u) :
    IsPlaneKernelLimit e θ c b ξ m := by
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  refine ⟨k, hk, fun f hf hs => ?_⟩
  obtain ⟨u, huc, h0, hb, ht, he⟩ := ha f hf hs
  have hv (n) := hl (u n) (huc n).1 (huc n).2.1 (huc n).2.2
  refine (he.kernelError e θ c b hd hk).extend m hf.aestronglyMeasurable h0 hb ht
    (fun i => integrable_planeKernelWeight_mul e θ c b _ (hk.1 i).1 (hk.1 i).2.1 _
      (hf.integrable_of_hasCompactSupport hs)) (fun n => (hv n).1)
    (fun n i => integrable_planeKernelWeight_mul e θ c b _ (hk.1 i).1 (hk.1 i).2.1 _
      ((huc n).1.integrable_of_hasCompactSupport (huc n).2.1)) (fun n => (hv n).2) ?_
  intro n
  have hsub : tsupport (fun z => (‖u n z‖ : ℂ)) ⊆ tsupport (u n) := by
    apply closure_mono
    intro z hz h
    exact hz (by simp [h])
  exact (hl _ (Complex.continuous_ofReal.comp (huc n).1.norm)
    ((huc n).2.1.norm.comp_left Complex.ofReal_zero) (hsub.trans (huc n).2.2)).2

end Error

theorem ae_unit_middle_planeHaar : ∀ᵐ z ∂μ₀, IsUnit z.1.2.1 :=
  ae_unit_of_scalar_translations μ₀ (fun z => z.1.2.1) measurable_fst.snd.fst
    (fun t => ((0, algebraMap ℝ A t, 0), 0)) (fun _ _ => rfl)

theorem ae_unit_middle_adelicPlaneMeasure (hc : ∀ i, θ (c i) = c i)
    (dx : Measure (ι → A)) (dw : Measure θ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels θ → Measure Xf) [∀ i, SFinite (ν i)] (m : rationalLevels θ → ℝ) :
    ∀ᵐ z ∂adelicPlaneMeasure θ c dx dw dy ν m, IsUnit z.1.2.1 := by
  have : Countable D := (Module.finBasis ℚ D).equivFun.injective.countable
  apply Measure.ae_sum_iff.mpr
  intro i
  apply ae_smul_measure _ _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_realPlaneMeasure θ c dx dw dy hc i)] with z hz
  exact hz.2

omit [Fintype ι] in
private theorem cutoff_support (n : ℕ) (f : Z → ℂ) :
    tsupport (fun z => (unitCutoff n z.1.2.1 : ℂ) * f z) ⊆ {z | IsUnit z.1.2.1} := by
  have h : tsupport (fun z => (unitCutoff n z.1.2.1 : ℂ) * f z) ⊆
      (fun z : Z => z.1.2.1) ⁻¹' tsupport (unitCutoff n) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage continuous_fst.snd.fst)
    intro z hz
    exact subset_tsupport _ (fun h => hz (by simp [h]))
  exact fun _ hz => tsupport_unitCutoff n (h hz)

variable [IsSimpleRing D] [Nonempty ι] (hfix : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
private theorem cutoff_error (f : Z → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    HasPlaneErrorMajorant e θ c f (fun n z => (unitCutoff n z.1.2.1 : ℂ) * f z) := by
  let dx : Measure A := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := A)).IsAddHaarMeasure
  obtain ⟨w,p,hp,hps,hn,hF,φ,hi,hsm,hdom⟩ :=
    exists_planeProductTest_majorant e θ c hfix hu hθ hd dx f hc hs
  let G := planeProductTest w p φ
  let v := fun n (x : A) => 1 - unitCutoff n x
  have hv (n) : Continuous (v n) := continuous_const.sub (continuous_unitCutoff n)
  have hb (n) (x : A) : v n x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (unitCutoff_mem n x).2, sub_le_self _ (unitCutoff_mem n x).1⟩
  let g := fun n (z : Z) => (v n z.1.2.1 : ℂ) * G z
  have hle (n z) : ‖g n z‖ ≤ ‖G z‖ := by
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n _).2
  refine ⟨g, fun n => hi.norm.mono' ?_ (ae_of_all _ (hle n)), fun n z => ?_, ?_,
    ⟨_, hi.norm, hle⟩, _, hsm.norm, fun n t => ?_⟩
  · exact (Complex.continuous_ofReal.comp ((hv n).comp continuous_fst.snd.fst)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · dsimp only [g]
    rw [← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hb n _).1, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hdom z) (hb n _).1
  · filter_upwards [ae_unit_middle_planeHaar e] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [unitCutoff_eventually hz] with n he
    simp [g, v, he]
  · exact norm_planePhaseIntegral_cutoff e θ c dx w p hp hps hn hF φ (v n) (hv n) (hb n) t

include hfix hu hθ hd in
/-- The kernel limit extends to all compact tests if the proposed limit
measure gives full measure to the real unit chart. -/
theorem IsPlaneChartKernelLimit.extend {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneChartKernelLimit e θ c b ξ m) (hξ : ∀ᵐ z ∂ξ, IsUnit z.1.2.1) :
    IsPlaneKernelLimit e θ c b ξ m := by
  obtain ⟨k, hk, hl⟩ := hl
  refine isPlaneKernelLimit_of_chart e θ c b hd _ ξ m hk hl ?_
  intro f hc hs
  refine ⟨fun n z => (unitCutoff n z.1.2.1 : ℂ) * f z, fun n => ⟨?_, hs.mul_left,
    cutoff_support n f⟩, fun z => by simp, fun n z => ?_, ?_, cutoff_error e θ c hfix hu hθ hd f hc hs⟩
  · exact (Complex.continuous_ofReal.comp ((continuous_unitCutoff n).comp continuous_fst.snd.fst)).mul hc
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (unitCutoff_mem n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitCutoff_mem n _).2
  · filter_upwards [hξ] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [unitCutoff_eventually hz] with n he
    simp [he]

include hfix hu hθ hd in
/-- Normalized plane measures with a common nonnegative weight satisfy the
kernel identity on every continuous compactly supported test. -/
theorem IsNormalizedPlaneFamily.kernelLimit
    {dx : Measure (ι → A)} {dw : Measure θ.realSkew} {dy : Measure Aˣ}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    {ν : rationalLevels θ → Measure Xf} (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    {m : ℝ} (hm : 0 ≤ m) :
    IsPlaneKernelLimit e θ c b (adelicPlaneMeasure θ c dx dw dy ν (fun _ => m)) m := by
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts e θ c b
  exact (h.chartKernelLimit e θ c b hfix dx dw dy hm).extend e θ c b hfix hu hθ hd
    (ae_unit_middle_adelicPlaneMeasure θ c hfix dx dw dy ν _)

end Langlands.Global.WeilSiegel
