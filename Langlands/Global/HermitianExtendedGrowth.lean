import Langlands.Global.HermitianExtendedDiscrepancy
import Langlands.Global.HermitianKernelGrowth

/-! # Temperate growth from kernels on extended Hermitian spaces -/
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
local notation "μ₀" => planeHaar e
local notation "Q" => adelicPlanePhase θ c
local notation "T" => phaseFourier μ₀ (adelicPlanePairing θ c)
local notation "P" => adelicPlanePairing θ c
open scoped ComplexConjugate
open Metric
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩

/-- A geometric limit of the periodized level kernels on compactly supported
continuous tests, with a fixed scalar multiplier. -/
def IsPlaneKernelLimit (ξ : Measure Z) (m : ℂ) : Prop :=
  ∃ k : LevelNeighborhood r → RowVector ℚ r → ℂ, IsLevelApproximation atBot k ∧
    ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → Integrable f ξ ∧
      Tendsto (fun i => m * planeKernelIntegral e θ c b f (k i)) atBot (𝓝 (∫ x, f x ∂ξ))

private theorem overlap_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (shiftedPlaneTest f x) z = phaseOverlap μ₀ f z := by
  unfold phaseOverlap shiftedPlaneTest
  rw [← integral_add_left_eq_self (μ := μ₀) (fun u => ‖f u‖ * ‖f (u + z)‖) x]
  simp only [add_assoc]

private theorem overlap_fourier_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (T (shiftedPlaneTest f x)) z = phaseOverlap μ₀ (T f) z := by
  simp [phaseOverlap, fourier_shiftedPlaneTest]

private theorem continuous_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

variable (ω : Measure (adelicPlaneSpace ι D))
private theorem plane_overlap_mono {U V : AddSubgroup F} {C C' : ℝ} {m : ℕ} {f : Z → ℂ}
    (h : HasOverlapBound ω (planeDisplacements U ι) m C f) (hu : U ≤ V) (hc : C ≤ C') :
    HasOverlapBound ω (planeDisplacements V ι) m C' f := by
  exact ⟨fun z hz => h.1 z fun hx => hz ⟨fun i => hu (hx.1 i),hu hx.2.1,hu hx.2.2⟩,
    fun z => (h.2 z).trans hc⟩

variable [IsSimpleRing D] [Nonempty ι] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hc hu hθ hd in
/-- Absolute convergence at every translate with a common bound on the phase sums. -/
theorem exists_bound_shiftedPlaneTest (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) :
    ∃ M : ℝ, ∀ x : Z, Summable (planePhaseIntegral e θ c (shiftedPlaneTest f x)) ∧
      ‖phaseIntegralSeries μ₀ Q (shiftedPlaneTest f x)‖ ≤ M := by
  have hi := hf.1
  have hf' := hf.transform
  obtain ⟨U,hU,C,hC,ho⟩ := exists_plane_overlap e μ₀ f hi.2.2 hi.2.1 (finrank ℝ X + 1)
  obtain ⟨V,hV,C',_,ho'⟩ := exists_plane_overlap e μ₀ _ hf'.2.2 hf'.2.1 (finrank ℝ X + 1)
  have huv : IsCompact ((U ⊔ V : AddSubgroup F) : Set F) := by
    have he : ((U ⊔ V : AddSubgroup F) : Set F) = (U : Set F) + (V : Set F) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  obtain ⟨δ,hδ,hgap⟩ := exists_graph_gap (U ⊔ V) huv
  let M := planeDecayConstant e δ (max C C') f
  refine ⟨‖∫ z, f z ∂μ₀‖ + phaseSumFactor (finrank ℝ θ.realSkew) * M, fun x => ?_⟩
  let g := shiftedPlaneTest f x
  have hg : Continuous g := hi.1.comp (continuous_const.add continuous_id')
  have hgi : Integrable g μ₀ := (measurePreserving_add_left μ₀ x).integrable_comp_of_integrable hi.2.1
  have hTg : Continuous (T g) := by
    have he : T g = fun y => T f y * conj (P x y : ℂ) := funext (fourier_shiftedPlaneTest e θ c f x)
    rw [he]
    exact hf'.1.mul (Complex.continuous_conj.comp (continuous_section P (continuous_adelicPlanePairing θ c) x))
  have hTgi : Integrable (T g) μ₀ := by
    apply hf'.2.1.norm.mono' hTg.aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [g, fourier_shiftedPlaneTest]
  have hinv (z : Z) : (∫ y, T g y * conj (P z y : ℂ) ∂μ₀) = g z := by
    rw [show g z = f (x + z) from rfl, ← hf.inversion hc hu (x + z)]
    simp only [g, fourier_shiftedPlaneTest, adelicPlanePairing_add_left, Circle.coe_mul, map_mul,
      mul_assoc]
  have hM : planeDecayConstant e δ (max C C') g = M := by
    unfold M planeDecayConstant g shiftedPlaneTest
    rw [integral_add_left_eq_self (fun z => ‖f z‖)]
  have hdec := hasGraphDecay_planePhaseIntegral e θ c (U ⊔ V) hθ huv hδ (le_max_of_le_left hC) g
    hg.measurable hgi hTg.measurable hTgi hinv
    (by simpa only [HasOverlapBound,g,overlap_shift] using
      plane_overlap_mono μ₀ ho (show U ≤ U ⊔ V from le_sup_left) (le_max_left C C'))
    (by simpa only [HasOverlapBound,g,overlap_fourier_shift] using
      plane_overlap_mono μ₀ ho' (show V ≤ U ⊔ V from le_sup_right) (le_max_right C C'))
  rw [hM] at hdec
  have hM₀ : 0 ≤ M := le_max_of_le_right (Real.sqrt_nonneg _)
  obtain ⟨hs, he⟩ := summable_of_graph_decay θ (U ⊔ V) hθ hd huv hδ hM₀ hgap _ hdec
  refine ⟨hs,?_⟩
  change ‖(∫ z, g z ∂μ₀) + ∑' t, planePhaseIntegral e θ c g t‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_tsum_le_tsum_norm hs.norm).trans ?_))
  · rw [show (∫ z, g z ∂μ₀) = ∫ z, f z ∂μ₀ from integral_add_left_eq_self f x]
  · simpa only [phaseSumFactor, mul_assoc] using he

private theorem exists_schwartz_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ φ : SchwartzMap E ℂ, HasCompactSupport φ ∧
      (∀ z, 0 ≤ (φ z).re) ∧ ∀ z, ‖z‖ < 1 → 1 ≤ (φ z).re := by
  obtain ⟨g, -, hg, hs, hn, h0⟩ :=
    exists_contDiff_tsupport_subset (E := E) (s := Set.univ) (x := 0) (n := ⊤) Filter.univ_mem
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp
    ((hs.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < g 0 by rw [h0]; norm_num)))
  let p := fun z : E => ((2 * g (δ • z) : ℝ) : ℂ)
  have hp : HasCompactSupport p := (hg.comp_homeomorph (Homeomorph.smulOfNeZero δ hd.ne')).comp_left
    (g := fun a => ((2 * a : ℝ) : ℂ)) (by simp)
  have hps : ContDiff ℝ (⊤ : ℕ∞) p :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.comp (contDiff_const.smul contDiff_id)))
  refine ⟨hp.toSchwartzMap hps, hp, fun z => ?_, fun z hz => ?_⟩
  · change 0 ≤ 2 * g (δ • z)
    exact mul_nonneg (by norm_num) (hn (Set.mem_range_self _)).1
  · change 1 ≤ 2 * g (δ • z)
    have hb : δ • z ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd hz
    have hl : 1 / 2 < g (δ • z) := he hb
    linarith

variable {ξ : Measure (adelicPlaneSpace ι D)} {m : ℂ}

include hc hu hθ hd in
/-- The compact-test kernel identity bounds every real projection cut out by
a compact set of finite coordinates. -/
theorem IsPlaneKernelLimit.hasTemperateGrowth (hl : IsPlaneKernelLimit e θ c b ξ m)
    {K : Set Xf} (hK : IsCompact K) : (planeBoxMeasure ξ K).HasTemperateGrowth := by
  obtain ⟨φ,hφ,hn,hb⟩ := exists_schwartz_majorant (E := X)
  obtain ⟨U,hU,ho,-⟩ := exists_compact_open_plane_subgroup hK
  let f := compactOpenPlaneTest U φ
  have hf : IsPlaneWignerTest e θ c f := isPlaneWignerTest_of_schwartzBruhat e θ c hc hu _
    (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e U hU ho φ))
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.prod hU)
    intro z hz
    have h : z.2 ∈ U := by
      by_contra ht
      exact hz (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' (U : Set Xf) from ht) _)
    refine ⟨subset_tsupport _ ?_, h⟩
    rwa [Function.mem_support, show f z = φ z.1 from indicator_of_mem
      (show z ∈ Prod.snd ⁻¹' (U : Set Xf) from h) _] at hz
  obtain ⟨M,hM⟩ := exists_bound_shiftedPlaneTest e θ c hc hu hθ hd f hf
  refine temperateGrowth_of_box_translates ξ f ?_ ho U.zero_mem hK ?_ (M := ‖m‖ * M) ?_
  · intro z
    unfold f compactOpenPlaneTest
    rw [Set.indicator]
    split
    · exact hn _
    · simp
  · intro z hx hy
    rw [show f z = φ z.1 from indicator_of_mem (show z ∈ Prod.snd ⁻¹' (U : Set Xf) from hy) _]
    exact hb _ hx
  · intro x y _
    let w : Z := (-x,-y)
    have hw : Continuous (shiftedPlaneTest f w) := hf.1.1.comp (continuous_const.add continuous_id')
    obtain ⟨k,hk,h⟩ := hl
    obtain ⟨hi,ht⟩ := h (shiftedPlaneTest f w) hw (hfs.comp_homeomorph (Homeomorph.addLeft w))
    have hv := tendsto_planeKernelIntegral e θ c b hd (shiftedPlaneTest f w)
      ((measurePreserving_add_left μ₀ w).integrable_comp_of_integrable hf.1.2.1) (hM w).1 hk
    let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
    refine ⟨hi,?_⟩
    change ‖∫ z, shiftedPlaneTest f w z ∂ξ‖ ≤ _
    rw [tendsto_nhds_unique ht (hv.const_mul m), norm_mul]
    exact mul_le_mul_of_nonneg_left (hM w).2 (norm_nonneg _)

end Langlands.Global.WeilSiegel
