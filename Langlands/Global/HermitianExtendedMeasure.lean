import Langlands.Global.HermitianExtendedTest
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Measures in the real unit chart of an extended Hermitian space -/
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
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "E" => (ι → A)
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)

local notation "P" => (E × θ.realSkew × Aˣ)

/-- Parametrization of the real fiber where the middle entry is invertible. -/
def realPlaneChart (i : rationalLevels θ) (p : P) : X :=
  (p.1, p.2.2, (θ.baseChange ℝ).hyperbolicLast (realPlaneBlock θ c) (realLevel θ i)
    p.1 p.2.2 p.2.1)

theorem continuous_realPlaneChart (i : rationalLevels θ) : Continuous (realPlaneChart θ c i) := by
  have hi := (θ.baseChange ℝ).linear.continuous_of_finiteDimensional
  have hinv : Continuous (fun y : Aˣ => (↑((θ.baseChange ℝ).units y)⁻¹ : A)) := by
    simp only [← AlgebraInvolution.units_inv, AlgebraInvolution.units_val]
    exact hi.comp (Units.continuous_val.comp continuous_inv)
  have hq := (realPlaneBlock_smooth θ c).continuous
  unfold realPlaneChart AlgebraInvolution.hyperbolicLast
  exact continuous_fst.prodMk ((Units.continuous_val.comp continuous_snd.snd).prodMk
    ((hinv.comp continuous_snd.snd).mul (by fun_prop)))

omit [Module.Finite ℚ D] in
theorem planeValueOver_realPlaneChart (hc : ∀ i, θ (c i) = c i) (i : rationalLevels θ) (p : P) :
    planeValueOver θ c ℝ (realPlaneChart θ c i p) = realLevel θ i :=
  ((θ.baseChange ℝ).hyperbolicValue_skew_last (realPlaneBlock θ c) (realLevel θ i)
    (realLevel_symmetric θ i) p.1 (realPlaneBlock_symmetric θ c hc p.1) p.2.2 p.2.1 p.2.1.property).1

/-- Compactness inside the chart controls all three parameters. -/
theorem isCompact_preimage_realPlaneChart (hc : ∀ i, θ (c i) = c i) (i : rationalLevels θ) {K : Set X}
    (hK : IsCompact K) (hunit : ∀ p ∈ K, IsUnit p.2.1) :
    IsCompact (realPlaneChart θ c i ⁻¹' K) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let w : X → θ.realSkew := fun p => ⟨(θ.baseChange ℝ).hyperbolicSkew p.2.1 p.2.2,
    (θ.baseChange ℝ).apply_hyperbolicSkew _ _⟩
  have hw : Continuous w := by
    have hi : Continuous (θ.baseChange ℝ) := (θ.baseChange ℝ).linear.continuous_of_finiteDimensional
    unfold w AlgebraInvolution.hyperbolicSkew
    fun_prop
  have hu : IsCompact ((Units.val : Aˣ → A) ⁻¹' ((fun p : X => p.2.1) '' K)) := by
    refine Units.isOpenEmbedding_val.isInducing.isCompact_preimage' (hK.image continuous_snd.fst) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hunit p hp
  apply ((hK.image continuous_fst).prod ((hK.image hw).prod hu)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_realPlaneChart θ c i))
  intro p hp
  refine ⟨⟨realPlaneChart θ c i p, hp, rfl⟩, ⟨realPlaneChart θ c i p, hp, ?_⟩,
    realPlaneChart θ c i p, hp, rfl⟩
  exact Subtype.ext ((θ.baseChange ℝ).hyperbolicValue_skew_last (realPlaneBlock θ c)
    (realLevel θ i) (realLevel_symmetric θ i) p.1 (realPlaneBlock_symmetric θ c hc p.1)
    p.2.2 p.2.1 p.2.1.property).2

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)

/-- Pushforward of the three coordinate measures at a fixed level. -/
def realPlaneMeasure (i : rationalLevels θ) : Measure X :=
  (dx.prod (dw.prod dy)).map (realPlaneChart θ c i)

theorem ae_realPlaneMeasure (hc : ∀ i, θ (c i) = c i) (i : rationalLevels θ) :
    ∀ᵐ p ∂realPlaneMeasure θ c dx dw dy i, planeValueOver θ c ℝ p = realLevel θ i ∧ IsUnit p.2.1 := by
  apply ae_map_iff ((continuous_realPlaneChart θ c i).measurable.aemeasurable) _ |>.mpr
  · exact Filter.Eventually.of_forall fun p => ⟨planeValueOver_realPlaneChart θ c hc i p, p.2.2.isUnit⟩
  · let : CompleteSpace A := FiniteDimensional.complete ℝ A
    exact (isClosed_eq (planeValueOver_real_smooth θ c).continuous continuous_const).measurableSet.inter
      (Units.isOpenEmbedding_val.isOpen_range.preimage continuous_snd.fst).measurableSet

private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

theorem integral_realPlaneMeasure (i : rationalLevels θ) {φ : X → ℂ}
    (hφ : Integrable φ (realPlaneMeasure θ c dx dw dy i)) :
    ∫ p, φ p ∂realPlaneMeasure θ c dx dw dy i = realPlaneIntegral θ c dx dw dy i φ := by
  have hm := (continuous_realPlaneChart θ c i).measurable.aemeasurable (μ := dx.prod (dw.prod dy))
  have hi := hφ.comp_aemeasurable hm
  rw [realPlaneMeasure, integral_map hm hφ.aestronglyMeasurable]
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_prod _ hx

/-- Tests compactly supported inside the patch are integrable on each chart. -/
theorem integrable_realPlaneMeasure (hs : ∀ i, θ (c i) = c i) (i : rationalLevels θ) {φ : X → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hu : ∀ p ∈ tsupport φ, IsUnit p.2.1) :
    Integrable φ (realPlaneMeasure θ c dx dw dy i) := by
  have hm := continuous_realPlaneChart θ c i
  apply (integrable_map_measure hφ.aestronglyMeasurable hm.measurable.aemeasurable).mpr
  apply (hφ.comp hm).integrable_of_hasCompactSupport
  apply (isCompact_preimage_realPlaneChart θ c hs i hc hu).of_isClosed_subset isClosed_closure
  exact closure_minimal (fun p hp => subset_tsupport φ hp) (isClosed_closure.preimage hm)

variable (K : Set (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ) (a : ℝ)

/-- Real measure of the unit patch, with finite test a fixed set and
level multiplicities given by the nonnegative part of `m`. -/
def realPlaneMeasureSum : Measure X :=
  Measure.sum fun i => (ENNReal.ofReal (m i) * ν i K) • realPlaneMeasure θ c dx dw dy i


private theorem integral_weighted_realPlaneMeasure (i : rationalLevels θ) (r : ℝ≥0∞)
    {φ : X → ℂ} (h : Integrable φ (r • realPlaneMeasure θ c dx dw dy i)) :
    ∫ p, φ p ∂r • realPlaneMeasure θ c dx dw dy i =
      (r.toReal : ℂ) * realPlaneIntegral θ c dx dw dy i φ := by
  rw [integral_smul_measure, Complex.real_smul]
  rcases eq_or_ne r 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne r ⊤ with ht | ht
  · simp [ht]
  rw [integral_realPlaneMeasure θ c dx dw dy i ((integrable_smul_measure h0 ht).mp h)]

/-- A measure with the given restriction has an absolutely convergent
expansion when tested against an integrable function vanishing off the patch. -/
theorem hasSum_realPlaneMeasure (hm : ∀ i, 0 ≤ m i) (μ : Measure X)
    (he : μ.restrict {p : X | IsUnit p.2.1} = realPlaneMeasureSum θ c dx dw dy K ν m)
    {φ : X → ℂ} (hφ : Integrable φ μ) (hu : ∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) :
    HasSum (fun i => ((m i * (ν i).real K : ℝ) : ℂ) *
      realPlaneIntegral θ c dx dw dy i φ) (∫ p, φ p ∂μ) := by
  have hi : Integrable φ (realPlaneMeasureSum θ c dx dw dy K ν m) := he ▸ hφ.restrict
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {p : X | IsUnit p.2.1}) hu, he]
  unfold realPlaneMeasureSum at hi ⊢
  convert! hasSum_integral_measure hi using 1
  funext i
  rw [integral_weighted_realPlaneMeasure θ c dx dw dy i _ (hi.mono_measure (Measure.le_sum
    (fun j => (ENNReal.ofReal (m j) * ν j K) • realPlaneMeasure θ c dx dw dy j) i)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm i), measureReal_def]

/-- The discrepancy between two ambient measures on the real space. -/
def realPlaneDiscrepancy (μ ρ : Measure X) (φ : X → ℂ) : ℂ :=
  (∫ p, φ p ∂μ) - ∫ p, φ p ∂ρ

theorem hasSum_realPlaneDiscrepancy (hm : ∀ i, 0 ≤ m i) (ha : 0 ≤ a) (μ ρ : Measure X)
    (hμ : μ.restrict {p : X | IsUnit p.2.1} = realPlaneMeasureSum θ c dx dw dy K ν m)
    (hρ : ρ.restrict {p : X | IsUnit p.2.1} = realPlaneMeasureSum θ c dx dw dy K ν (fun _ => a))
    {φ : X → ℂ} (hφ : Integrable φ μ) (hφ' : Integrable φ ρ)
    (hu : ∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) :
    HasSum (fun i => planeFiniteWeight θ K ν m a i * realPlaneIntegral θ c dx dw dy i φ)
      (realPlaneDiscrepancy μ ρ φ) := by
  have h := (hasSum_realPlaneMeasure θ c dx dw dy K ν m hm μ hμ hφ hu).sub
    (hasSum_realPlaneMeasure θ c dx dw dy K ν (fun _ => a) (fun _ => ha) ρ hρ hφ' hu)
  simpa only [realPlaneDiscrepancy, planeFiniteWeight, sub_mul, Complex.ofReal_sub] using h

/-- Two finite-on-compact measures with prescribed restrictions to the unit chart
compare the masses if their difference is bounded along the real action. -/
theorem mass_eq_of_realPlaneMeasures [IsSimpleRing D] [Nonempty ι]
    (hθ : θ.IsSecondKind) (hc : ∀ i, θ (c i) = c i) (hK : IsCompact K) (ho : IsOpen K)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i)
    (hm : ∀ i, 0 ≤ m i) (ha : 0 ≤ a) (μ ρ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hμ : μ.restrict {p : X | IsUnit p.2.1} = realPlaneMeasureSum θ c dx dw dy K ν m)
    (hρ : ρ.restrict {p : X | IsUnit p.2.1} = realPlaneMeasureSum θ c dx dw dy K ν (fun _ => a))
    (hbound : ∀ φ : SchwartzMap X ℂ, ∃ M : ℝ, ∀ t : ℝˣ, 0 < (t : ℝ) →
      ∀ u, ‖realPlaneDiscrepancy μ ρ (realPlaneAction θ c t u φ)‖ ≤ M)
    (i : rationalLevels θ) (hs : ∃ x ∈ K, x ∈ (ν i).support) (hfin : ν i K ≠ ⊤) : m i = a := by
  refine mass_eq_of_bounded_planeDiscrepancy θ c dx dw dy K ν m a hθ hc hK ho hν
    (realPlaneDiscrepancy μ ρ) ?_ hbound i hs hfin
  intro φ hφ hk hu
  exact (hasSum_realPlaneDiscrepancy θ c dx dw dy K ν m a hm ha μ ρ hμ hρ
    (hφ.integrable_of_hasCompactSupport hk) (hφ.integrable_of_hasCompactSupport hk) hu).tsum_eq.symm

end Langlands.Global.WeilSiegel
