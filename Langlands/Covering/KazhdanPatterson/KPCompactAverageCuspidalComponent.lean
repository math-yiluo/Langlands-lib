import Langlands.Covering.CentralCoverCompactAverageSmooth
import Langlands.Covering.CentralCoverCompactKernelPairing
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionTransport

/-! # Detecting cuspidal components by finite compact averages -/

noncomputable section

open MeasureTheory Filter Set NumberField TopologicalSpace
open Langlands.Covering Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.CompactRepresentativeWeights
open Langlands.Covering.CentralCover (coverRightCompactKernelAverage)
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D

variable (B : Subgroup D.cocycle.Extension)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [CompactSpace (AdeleQuotient K)] in
include hOpen hπ in
/-- Smooth metaplectic forms have polynomial growth, uniformly after right translation
by a compact subgroup. -/
theorem exists_kpCompactTranslateBound (hr : 0 < r) [CompactSpace B]
    {ε : A →* ℂˣ} {φ : E → ℂ} (hφ : IsKPSmoothMetaplecticForm D σ ε φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ g, ∀ b : B,
      ‖φ (g * b)‖ ≤ C * AdelicMatrixHeight.height K r (p g) ^ N := by
  obtain ⟨N, hN⟩ := hφ.2.2.2.2.2.2
  obtain ⟨C, hC, hCb⟩ := hN 1
  have hone : envelopingDerivative p 1 φ = φ := by
    funext x
    obtain ⟨h, hh⟩ := hφ.2.2.2.2.1 x
    rw [envelopingDerivative_eq_of_slice (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) 1 hh,
      ArchimedeanGL.envelopingAction_one]
    have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using heq.symm
  rw [hone] at hCb
  let ht (g : E) := AdelicMatrixHeight.height K r (p g)
  have hht : Continuous ht := (AdelicMatrixHeight.continuous_height K hr).comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hht.comp (continuous_subtype_val : Continuous (Subtype.val : B → E))).continuousOn
  have hp (g : E) : 0 ≤ ht g := zero_le_one.trans (AdelicMatrixHeight.one_le_height K r hr _)
  refine ⟨C * |M| ^ N, by positivity, N, fun g b => (hCb _).trans ?_⟩
  have hb : ht b ≤ |M| := (le_abs_self _).trans ((hM b (mem_univ _)).trans (le_abs_self _))
  have hmul : ht (g * b) ≤ ht g * |M| := by
    unfold ht
    rw [map_mul]
    exact (AdelicMatrixHeight.height_mul_le K r hr _ _).trans (mul_le_mul_of_nonneg_left hb (hp _))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp _) hmul N) hC).trans_eq ?_
  rw [mul_pow, mul_comm (ht g ^ N), ← mul_assoc]

omit [CompactSpace (AdeleQuotient K)] in
include hOpen hπ in
/-- The compact averages of a smooth metaplectic form are continuous and of moderate growth. -/
theorem kpCompactAverage_moderateGrowth (hr : 0 < r) [CompactSpace B]
    (m : Measure B) [IsProbabilityMeasure m] (a : C(B, ℂ))
    {ε : A →* ℂˣ} {φ : E → ℂ} (hφ : IsKPSmoothMetaplecticForm D σ ε φ) :
    Continuous (coverRightCompactKernelAverage B m a φ) ∧
      HasModerateGrowth p (coverRightCompactKernelAverage B m a φ) := by
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨C, hC, N, hN⟩ := exists_kpCompactTranslateBound D hOpen hπ σ B hr hφ
  refine ⟨CentralCover.continuous_coverRightCompactKernelAverage B m a hφ.1,
    ‖a‖ * C, by positivity, N, fun g => ?_⟩
  refine (norm_integral_le_of_norm_le (integrable_const (μ := m)
    (‖a‖ * C * AdelicMatrixHeight.height K r (p g) ^ N)) (Eventually.of_forall fun b => ?_)).trans_eq
      (by simp)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (a.norm_coe_le_norm b) (hN g b) (norm_nonneg _) (norm_nonneg _)

/-- A nonzero cuspidal component of a smooth form is detected by some compact
right average with a finite left-translation weight. -/
def KPCompactAverageCuspidalComponentStatement [Finite A] [CompactSpace B] : Prop :=
  letI := D.adelic_isTopologicalGroup hOpen
  ∀ (m : Measure B), m.IsHaarMeasure → IsProbabilityMeasure m → 0 < r →
    ∀ {ε : A →* ℂˣ} {φ : E → ℂ}, IsKPSmoothMetaplecticForm D σ ε φ → ∀ P : BlockShape r,
      (∀ a : C(B, ℂ), a ∈ finiteWeights → KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P
        (coverRightCompactKernelAverage B m a φ)) → KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ

theorem kpCompactAverageCuspidalComponent [Finite A] [CompactSpace B] :
    KPCompactAverageCuspidalComponentStatement D hOpen hπ hA σ hσ B := by
  intro m hm hm1 hr ε φ hφ P hvan μ hμ F hF χ hχ hdec
  let := D.adelic_isTopologicalGroup hOpen
  have hp := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  let := hp.t2Space
  let : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    (GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)).smooth
  let := hp.locallyCompactSpace
  let := hp.secondCountableTopology
  have hpc : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  set θ := genuineEisensteinSeries σ P χ with hθ_def
  have : Countable K := numberField_countable K
  have : Countable (RationalGL K r) := inferInstance
  have hθm : Measurable θ :=
    Measurable.tsum fun _ => (hχ.1.comp (continuous_const.mul continuous_id)).measurable
  have hθle : ∀ g, ‖θ g‖ₑ ≤ ∑' c : RationalParabolicCosets K P, ‖χ (σ (Quotient.out c) * g)‖ₑ :=
    fun g => enorm_tsum_le_tsum_enorm
  -- The adelic matrix height on the cover.
  set ht : E → ℝ := fun g => AdelicMatrixHeight.height K r (p g) with hht_def
  have hhtc : Continuous ht := (AdelicMatrixHeight.continuous_height K hr).comp hpc
  have hht1 : ∀ g, 1 ≤ ht g := fun g => AdelicMatrixHeight.one_le_height K r hr (p g)
  have hbint : ∀ (C : ℝ) (k : ℕ),
      Integrable (fun g => C * ht g ^ k * ‖θ g‖) (μ.restrict F) := by
    intro C k
    have hk : Integrable (fun g => ht g ^ k * ‖θ g‖) (μ.restrict F) := by
      refine ⟨((hhtc.pow k).aestronglyMeasurable.mul hθm.aestronglyMeasurable.norm), ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun g => ?_) (hdec k)
      rw [enorm_mul, Real.enorm_eq_ofReal (pow_nonneg (zero_le_one.trans (hht1 g)) k),
        enorm_norm]
      exact mul_le_mul' le_rfl (hθle g)
    simpa only [mul_assoc] using hk.const_mul C
  obtain ⟨C, -, N, hN⟩ := exists_kpCompactTranslateBound D hOpen hπ σ B hr hφ
  refine CentralCover.integral_mul_eq_zero_of_finiteWeightAverages B m hφ.1
    hθm.stronglyMeasurable (hbint C N) ?_ ?_
  · intro g b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hN g b) (norm_nonneg _)
  · exact fun a ha => (hvan a ha μ hμ F hF χ hχ hdec).2

end Langlands.KazhdanPatterson
