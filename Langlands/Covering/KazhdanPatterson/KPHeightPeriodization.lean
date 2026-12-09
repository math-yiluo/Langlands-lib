import Langlands.Global.LeftCosetHeightPeriodization
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-!
# Unfolding height moments on the Kazhdan–Patterson cover
-/

noncomputable section

universe u w

open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped ENNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

include hOpen hπ hσ in
theorem kpRationalRange_isDiscrete :
    letI := D.adelicTopology
    IsDiscrete (σ.range : Set D.cocycle.Extension) := by
  letI := D.adelicTopology
  have hdisc := rationalLift_discreteTopology
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ)
  rw [isDiscrete_iff_discreteTopology]
  rwa [range_kpCoverRationalLift] at hdisc

/-- The projected adelic matrix height with a lower bound of one, including rank zero. -/
def kpPeriodizationHeight (g : D.cocycle.Extension) : ℝ :=
  max 1 (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g))

omit [Finite A] in
include hOpen hπ in
theorem continuous_kpPeriodizationHeight :
    letI := D.adelicTopology
    Continuous (kpPeriodizationHeight D) := by
  letI := D.adelicTopology
  have hh : Continuous (AdelicMatrixHeight.height K r) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst r
      haveI : Subsingleton (AdelicGL K 0) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
      have heq : AdelicMatrixHeight.height K 0 = fun _ => AdelicMatrixHeight.height K 0 1 :=
        funext fun g => congrArg (AdelicMatrixHeight.height K 0) (Subsingleton.elim g 1)
      rw [heq]
      exact continuous_const
    · exact AdelicMatrixHeight.continuous_height K hr
  exact continuous_const.max (hh.comp (kpNumberFieldAdelicProjection_continuous D hOpen hπ))

omit [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem kpPeriodizationHeight_eq (hr : 0 < r) (g : D.cocycle.Extension) :
    kpPeriodizationHeight D g = AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) :=
  max_eq_right (AdelicMatrixHeight.one_le_height K r hr _)

omit [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem projectedHeight_nonneg (g : D.cocycle.Extension) :
    0 ≤ AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) := by
  unfold AdelicMatrixHeight.height
  apply mul_nonneg
  · exact Finset.prod_nonneg fun v _ => pow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (MatrixInverseHeight.localMaximum_nonneg _ _)) _
  · exact finprod_nonneg fun v => MatrixInverseHeight.localMaximum_nonneg _ _

local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)

/-- Finite unfolded moments imply finite height moments of the rational parabolic
periodization on a single fundamental domain of the rational lift. -/
theorem exists_kp_fundamentalDomain_height_moments (P : BlockShape r) (f : E → ℂ) :
    letI := D.adelicTopology
    letI : MeasurableSpace E := borel _
    letI : BorelSpace E := ⟨rfl⟩
    letI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
    letI : SecondCountableTopology E :=
      (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).secondCountableTopology
    Continuous f →
    (∀ γ ∈ P.parabolic K, ∀ g, f (σ γ * g) = f g) →
    ∀ (μ : Measure E) [μ.IsMulLeftInvariant],
    let Λ := (P.parabolic K).map σ
    (∀ N : ℕ, ∫⁻ q : LeftCosetSpace Λ,
        ENNReal.ofReal (orbitHeight σ.range (kpPeriodizationHeight D) q.out ^ N) * ‖f q.out‖ₑ
        ∂discreteQuotientMeasure Λ
          ((kpRationalRange_isDiscrete D hOpen hπ σ hσ).mono (Subgroup.map_le_range _ _)) μ < ∞) →
    ∃ F : Set E, IsFundamentalDomain σ.range F μ ∧ ∀ N : ℕ,
      (∫⁻ g in F, ENNReal.ofReal (AdelicMatrixHeight.height K r
          (kpNumberFieldAdelicProjection D g) ^ N) *
        ∑' c : RationalParabolicCosets K P, ‖f (σ (Quotient.out c) * g)‖ₑ ∂μ) < ∞ := by
  letI := D.adelicTopology
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  haveI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  haveI : SecondCountableTopology E :=
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).secondCountableTopology
  intro hf hinv μ hμ
  dsimp only
  intro hmoment
  let Λ := (P.parabolic K).map σ
  have hΛ : Λ ≤ σ.range := Subgroup.map_le_range _ _
  have hσinj : Function.Injective σ := by
    intro x y heq
    apply AdelicGL.rational_injective K r
    simpa only [hσ] using congrArg (kpNumberFieldAdelicProjection D) heq
  have hnorm (l : E) (hl : l ∈ Λ) (g : E) : ‖f (l * g)‖ₑ = ‖f g‖ₑ := by
    obtain ⟨γ, hγ, rfl⟩ := hl
    rw [hinv γ hγ g]
  obtain ⟨F, hF, hbound⟩ := exists_fundamentalDomain_lintegral_height Λ σ.range hΛ
    (kpRationalRange_isDiscrete D hOpen hπ σ hσ) μ
    (continuous_kpPeriodizationHeight D hOpen hπ).measurable (fun _ => le_max_left _ _)
    hf.enorm.measurable hnorm
  refine ⟨F, hF, fun N => ?_⟩
  have hsum g :=
    nonnegativePeriodization_map_range σ hσinj (P.parabolic K) (f := fun x => ‖f x‖ₑ) hnorm g
  have hweight (g : E) :
      ENNReal.ofReal (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ N) ≤
        ENNReal.ofReal (kpPeriodizationHeight D g ^ N) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (projectedHeight_nonneg D g) (le_max_right _ _) _)
  refine lt_of_le_of_lt (lintegral_mono fun g => ?_)
    (lt_of_le_of_lt (hbound N) (ENNReal.mul_lt_top (by finiteness) (hmoment N)))
  rw [← hsum g]
  exact mul_le_mul_left (hweight g) _

end Langlands.KazhdanPatterson
