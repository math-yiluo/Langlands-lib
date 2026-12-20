import Langlands.Global.HermitianExtendedDensity
import Langlands.Global.PhaseThetaGrowth

/-! # Fourier invariance of the extended Hermitian theta discrepancy -/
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
open Filter Metric

omit [Fintype ι] [Module.Finite ℚ D] in
theorem isCompact_planeDisplacements (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] D))
    (hU : IsCompact (U : Set F)) : IsCompact (planeDisplacements U ι : Set Xf) := by
  convert (isCompact_univ_pi fun _ : ι => hU).prod (hU.prod hU) using 1
  ext x
  simp [planeDisplacements,Set.mem_pi]

/-- Restrict to a finite adelic box and project to the real coordinates. -/
def planeBoxMeasure (ξ : Measure (adelicPlaneSpace ι D)) (K : Set (planeSpaceOver ι D Af)) : Measure X :=
  (ξ.restrict (Prod.snd ⁻¹' K)).map Prod.fst

/-- Rapid decay in real coordinates gives integrability as soon as every
finite adelic box has temperate projected measure. -/
theorem integrable_plane_of_growth (ξ : Measure (adelicPlaneSpace ι D))
    (hg : ∀ K : AddSubgroup Xf, IsCompact (K : Set Xf) → (planeBoxMeasure ξ K).HasTemperateGrowth)
    (f : Z → ℂ) (hf : IsPlaneRowTest e f) : Integrable f ξ := by
  obtain ⟨S,hS,hs⟩ := exists_plane_finite_support e f hf.2.2
  obtain ⟨U,hU,hu⟩ := exists_planeDisplacements_of_compact hS
  let K := planeDisplacements U ι
  have hK : IsCompact (K : Set Xf) := isCompact_planeDisplacements U hU
  obtain ⟨m,hm⟩ := (hg K hK).exists_integrable
  obtain ⟨C,_,hC⟩ := exists_plane_real_bound e f hf.2.2 m
  have he : (Prod.snd ⁻¹' (K : Set Xf)).indicator f = f := by
    funext x
    by_cases hx : x.2 ∈ K
    · exact indicator_of_mem (show x ∈ Prod.snd ⁻¹' (K : Set Xf) from hx) f
    · have hz : f x = 0 := Classical.byContradiction fun h => hx (hu (hs x h))
      simp [indicator, hz]
  rw [← he,integrable_indicator_iff (measurable_snd hK.measurableSet)]
  unfold planeBoxMeasure at hm
  refine ((hm.comp_aemeasurable measurable_fst.aemeasurable).const_mul (2 ^ m * C)).mono'
    hf.1.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖f x‖ ≤ 2 ^ m * C * (1 + ‖x.1‖) ^ (-(m : ℝ))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hx : 1 + ‖x.1‖ ≤ 2 * max 1 ‖x.1‖ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx m) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC x) (by positivity)

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
local notation "Λ" => planeVectorLattice ι D
local notation "T" => adelicPlaneAction θ c
local notation "sd" => planeIsometryDomain θ c
local notation "P" => adelicPlanePairing θ c
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
attribute [local instance] planeIsometriesOver_locallyCompact
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
variable (μ : Measure (adelicPlaneIsometries θ c))
local notation "η" => μ.restrict (sd)
local notation "ξ" => planeThetaMeasure θ c μ

/-- Difference of the punctured theta integral and the phase series multiplied
by the quotient mass of the ambient group. -/
def planeThetaDiscrepancy (f : Z → ℂ) : ℂ :=
  (∫ x, f x ∂ξ) - (η).real univ • phaseIntegralSeries μ₀ Q f

variable [IsSimpleRing D] [μ.IsHaarMeasure]
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (hξ : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ))

include hc hu hξ in
theorem planeThetaMeasure_growth (K : AddSubgroup Xf) (hK : IsCompact (K : Set Xf)) :
    (planeBoxMeasure (ξ) K).HasTemperateGrowth := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let : IsFiniteMeasure (η) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact planeIsometryDomain_finite_of_theta θ c hc hu μ hξ⟩
  apply thetaBoxMeasure_hasTemperateGrowth (Λ) (η) (fun g => (T g).toHomeomorph.toMeasurableEquiv) K hK.measurableSet
    (fun _ hx _ hy => K.sub_mem hx hy) (fun γ => (continuous_adelicPlaneAction θ c γ).measurable)
    (Eventually.of_forall fun g γ δ => map_sub (T g) (γ:Z) (δ:Z))
  change planeBoxMeasure (ξ) K (ball (0:X) 2) ≠ ⊤
  rw [planeBoxMeasure,Measure.map_apply measurable_fst measurableSet_ball,
    Measure.restrict_apply (measurable_fst measurableSet_ball)]
  exact ne_top_of_le_ne_top ((isCompact_closedBall (0:X) 2).prod hK).measure_lt_top.ne
    (measure_mono fun _ h => ⟨ball_subset_closedBall h.1,h.2⟩)

include hc hu hξ in
theorem planeThetaDiscrepancy_fourier (f : Z → ℂ)
    (hf : planeRowTest e f ∈ schwartzBruhat ℚ d)
    (ha : ∀ g : G, planeRowTest e (f ∘ T g) ∈ schwartzBruhat ℚ d) :
    planeThetaDiscrepancy e θ c μ (FT f) = planeThetaDiscrepancy e θ c μ f := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let : IsFiniteMeasure (η) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact planeIsometryDomain_finite_of_theta θ c hc hu μ hξ⟩
  have hg := planeThetaMeasure_growth θ c μ hc hu hξ
  let : MeasurableSingletonClass Z := ⟨fun x => isClosed_singleton.measurableSet⟩
  exact integral_puncturedThetaMeasure_sub_series_fourier (Λ) (η)
    (fun g => (T g).toHomeomorph.toMeasurableEquiv)
    (fun γ => (continuous_adelicPlaneAction θ c γ).measurable) μ₀ P Q f
    (Eventually.of_forall fun g => ⟨measurePreserving_adelicPlaneAction e θ c hc hu g,
      adelicPlanePairing_isometry θ c g⟩)
    (Eventually.of_forall fun g => map_zero (T g))
    (Eventually.of_forall fun g => hasSum_planePoisson e θ c hc hu _ (ha g))
    (integrable_plane_of_growth e (ξ) hg f (isPlaneRowTest_of_schwartzBruhat e f hf))
    (integrable_plane_of_growth _ (ξ) hg _ (planeFourier_isPlaneRowTest e θ c hc hu f hf))
    (quadraticPhaseSeries_adelicPlane_fourier θ c e hc hu f hf)

include hc hu hξ in
theorem planeThetaDiscrepancy_compactOpen (K : Set Xf) (hk : IsCompact K) (ho : IsOpen K)
    (φ : SchwartzMap X ℂ) :
    planeThetaDiscrepancy e θ c μ (FT (compactOpenPlaneTest K φ)) =
      planeThetaDiscrepancy e θ c μ (compactOpenPlaneTest K φ) :=
  planeThetaDiscrepancy_fourier e θ c μ hc hu hξ _
    (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e K hk ho φ))
    (compactOpenPlaneTest_action e θ c K hk ho φ)

end Langlands.Global.WeilSiegel
