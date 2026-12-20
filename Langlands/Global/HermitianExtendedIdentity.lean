import Langlands.Global.HermitianExtendedGrowth
import Langlands.Global.HermitianKernelBound
import Langlands.Global.SchwartzDyadicEnvelope

/-! # From compact-test kernels to the full Hermitian phase identity -/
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
open Metric
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance

/-- The pullback to the extended Hermitian space of the periodized level kernel. -/
def planeKernelWeight (k : RowVector ℚ r → ℂ) (z : Z) :=
  periodization ℚ r k (planeLevelRow θ c b z)

theorem integrable_planeKernelWeight_mul (k : RowVector ℚ r → ℂ) (hc : Continuous k)
    (hs : HasCompactSupport k) (f : Z → ℂ) (hf : Integrable f μ₀) :
    Integrable (fun z => f z * planeKernelWeight θ c b k z) μ₀ := by
  let p := quotientPeriodization ℚ r k hc (rowDominated_of_compact hc hs)
  have he (z) : planeKernelWeight θ c b k z = p (planeLevelClass θ c b z) :=
    (quotientPeriodization_mk _ _ _ _ _ _).symm
  simp_rw [he]
  exact hf.mul_bdd (c := ‖p‖) (p.continuous.comp
    (continuous_planeLevelClass θ c b)).aestronglyMeasurable (ae_of_all _ fun z => p.norm_coe_le_norm _)

private theorem plane_box_tail (f : Z → ℂ) (U : Set Xf) (hU : IsCompact U)
    (φ : SchwartzMap X ℂ) (hf : ∀ z, ‖f z‖ ≤ ‖compactOpenPlaneTest U φ z‖)
    (p : SchwartzMap X ℂ) (hp : ∀ x, (1 + ‖x‖) * ‖φ x‖ ≤ (p x).re) :
    HasSmallTail f (fun z => (compactOpenPlaneTest U p z).re) := by
  intro ε hε
  refine ⟨closedBall (0 : X) ε⁻¹ ×ˢ U,
    (isCompact_closedBall _ _).prod hU, fun z hz => ?_⟩
  refine (hf z).trans ?_
  by_cases h : z ∈ Prod.snd ⁻¹' U
  · dsimp only
    rw [compactOpenPlaneTest, indicator_of_mem h, compactOpenPlaneTest, indicator_of_mem h]
    have hlt : ε⁻¹ < ‖z.1‖ := by
      by_contra! hle
      exact hz ⟨by simpa using hle, h⟩
    change ‖φ z.1‖ ≤ ε * (p z.1).re
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp z.1) hε.le)
    rw [← mul_assoc, mul_comm ε]
    exact le_mul_of_one_le_left (norm_nonneg _) ((inv_le_iff_one_le_mul₀ hε).mp
      (hlt.le.trans (le_add_of_nonneg_left zero_le_one)))
  · simp [compactOpenPlaneTest, h]
 
variable [IsSimpleRing D] [Nonempty ι] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hc hu hθ hd in
/-- The real part of a Wigner test, if nonnegative, admits a convergent
integral bound when weighted by absolute values of the level kernels. -/
theorem hasKernelBound_planeKernelWeight (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f)
    (hn : ∀ z, 0 ≤ (f z).re) {J : Type*} {l : Filter J} {k : J → RowVector ℚ r → ℂ}
    (hk : IsLevelApproximation l k) :
    HasKernelBound μ₀ l (fun i => planeKernelWeight θ c b (k i)) (fun z => (f z).re) := by
  let g := fun i z => f z * planeKernelWeight θ c b (absLevelKernel (k i)) z
  have hi (i) : Integrable (g i) μ₀ := integrable_planeKernelWeight_mul e θ c b _
    (hk.abs.1 i).1 (hk.abs.1 i).2.1 f hf.1.2.1
  refine ⟨fun i z => (g i z).re, fun i => (hi i).re, fun i z => ?_,
    (phaseIntegralSeries μ₀ Q f).re, ?_⟩
  · have him : (planeKernelWeight θ c b (absLevelKernel (k i)) z).im = 0 := by
      unfold planeKernelWeight periodization absLevelKernel
      rw [← Complex.ofReal_tsum, Complex.ofReal_im]
    dsimp only [g]
    rw [Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_periodization_le_absLevelKernel _ (hk.1 i).1
      (hk.1 i).2.1 _) (hn z)
  · have ht := tendsto_planeKernelIntegral e θ c b hd f hf.1.2.1
      (summable_planePhaseIntegral_wigner e θ c hc hu hθ hd f hf) hk.abs
    refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr fun i => ?_
    exact (integral_re (hi i)).symm

variable {ξ : Measure (adelicPlaneSpace ι D)} {m : ℂ}

include hc hu hθ hd in
/-- Extending the compact-test identity to Wigner tests. -/
theorem IsPlaneKernelLimit.integral_eq_phase (hl : IsPlaneKernelLimit e θ c b ξ m)
    (f : Z → ℂ) (hf : IsPlaneWignerTest e θ c f) :
    (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  have hg (K : AddSubgroup Xf) (hK : IsCompact (K : Set Xf)) :=
    hl.hasTemperateGrowth e θ c b hc hu hθ hd hK
  have hi := integrable_plane_of_growth e ξ hg f hf.1
  obtain ⟨k,hk,h⟩ := hl
  have hv := tendsto_planeKernelIntegral e θ c b hd f hf.1.2.1
    (summable_planePhaseIntegral_wigner e θ c hc hu hθ hd f hf) hk
  obtain ⟨U,hU,ho,φ,hφ⟩ := (hasTestDecay_of_planeRow e hf.1.2.2).planeBox
  obtain ⟨ψ,hψ⟩ := exists_schwartz_envelope φ
  let p : SchwartzMap X ℂ := ψ.postcompCLM Complex.ofRealCLM
  have hp (x : X) : (1 + ‖x‖) * ‖φ x‖ ≤ (p x).re := hψ x
  let g := compactOpenPlaneTest U p
  have hn (z : Z) : 0 ≤ (g z).re := by
    unfold g compactOpenPlaneTest
    rw [Set.indicator]
    split
    · exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hp z.1)
    · simp
  have hw : IsPlaneWignerTest e θ c g := isPlaneWignerTest_of_schwartzBruhat e θ c hc hu _
    (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e U hU ho p))
  have hgi := integrable_plane_of_growth e ξ hg g hw.1
  obtain ⟨W,hW,hdom,M,hM⟩ := hasKernelBound_planeKernelWeight e θ c b hc hu hθ hd g hw hn hk
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  refine integral_eq_of_kernel_limit μ₀ ξ (fun i => planeKernelWeight θ c b (k i)) m ?_
    f hf.1.1 hi (fun i => integrable_planeKernelWeight_mul e θ c b _ (hk.1 i).1 (hk.1 i).2.1 f hf.1.2.1)
    _ hv _ hn hgi.re (plane_box_tail f U hU φ (hφ ()) p hp) W hW hdom hM
  intro u hu hus
  exact ⟨(h u hu hus).1, fun i => integrable_planeKernelWeight_mul e θ c b _ (hk.1 i).1
    (hk.1 i).2.1 u (hu.integrable_of_hasCompactSupport hus), (h u hu hus).2⟩

include hc hu hθ hd in
theorem IsPlaneKernelLimit.isPlanePhaseMeasure (μ : Measure (adelicPlaneIsometries θ c))
    (hl : IsPlaneKernelLimit e θ c b ξ ((μ.restrict (planeIsometryDomain θ c)).real univ : ℂ)) :
    IsPlanePhaseMeasure e θ c μ ξ := by
  intro f hf
  rw [hl.integral_eq_phase e θ c b hc hu hθ hd f hf, Complex.real_smul]

end Langlands.Global.WeilSiegel
