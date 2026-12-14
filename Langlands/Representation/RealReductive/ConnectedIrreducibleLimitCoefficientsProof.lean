import Langlands.Representation.RealReductive.CartanSphericalOrbitalBound
import Langlands.Representation.RealReductive.InvariantIntegralRegularityProof
import Langlands.Representation.RealReductive.InnerOrbitalExtension
import Langlands.Representation.RealReductive.ConnectedLimitWeightedReduction
import Langlands.Representation.RealReductive.ConnectedLimitCharacterBoundProof

/-! # Bifinite coefficients of irreducible limits on connected groups -/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Langlands.RealReductive
open RealReductiveGroup

universe u v w

namespace InnerOrbital

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  [m : MeasurableSpace R.zeroGroup] [hb : BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (d : R.IwasawaCoordinates)
  (π : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ) (B : ℝ)

private theorem weight_of_real_points (hR : R.IsConnectedRealPoints)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) (hB : 0 ≤ B)
    (hnum : ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  have he : m = borel R.zeroGroup := hb.measurable_eq
  subst m
  refine exists_integrable_mul_sphericalXiWeight_of_invariantIntegralRegularity
    invariantIntegralRegularity hR d (by exact continuous_const) hΘ (growth := 0) le_rfl ?_
  intro t _
  refine ⟨B, hB, fun s hs => ?_⟩
  simpa only [Real.rpow_zero, mul_one] using hnum (s : R.zeroGroup) hs

open private replay substConstants from
  Langlands.Representation.RealReductive.InnerOrbitalExtension
open Lean Meta Elab Tactic

local elab "replay_limit_weight" : tactic => withMainContext do
  let n := ``weight_of_real_points
  let (_, s) ← (replay n).run {}
  let result := substConstants s (mkConst n [.param `u, .param `v, .param `w])
  closeMainGoalUsing `replay_limit_weight fun _ _ => pure result

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem weight_of_dense_inner :
    ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup A G)
      [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (d : R.IwasawaCoordinates)
      (π : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ) (B : ℝ),
      DenseInner R → IsRegularCharacterFunction π 1 μ Θ → 0 ≤ B →
      (∀ x : R.zeroGroup, R.IsRegular (x : G) →
        Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B) →
      ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  replay_limit_weight

/-- The weighted trace estimate only needs a bound for the normalized character.
In particular there is no temperedness assumption on the representation. -/
theorem weighted_character_integral_of_connected [ConnectedSpace G]
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) (hB : 0 ≤ B)
    (hnum : ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫⁻ y : R.zeroGroup, ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ∂μ) < ∞ := by
  obtain ⟨r, hr, hint⟩ := weight_of_dense_inner R μ d π Θ B
    (of_connected R R.isInnerType_of_connectedSpace) hΘ hB hnum
  refine ⟨r, hr, lt_of_le_of_lt (lintegral_mono ?_) hint.hasFiniteIntegral⟩
  intro y
  change ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ≤
    ‖Θ y * (XiLocalization.weight d r y : ℂ)‖ₑ
  rw [enorm_mul, ← ofReal_norm (↑(XiLocalization.weight d r y) : ℂ), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (XiLocalization.weight_pos d r _), mul_comm]

end InnerOrbital

/-- On a connected group, bifinite coefficients of any irreducible Hilbert realization
of a limit of discrete series lie in every `Lᵖ` with real `p > 2`. -/
theorem connectedIrreducibleLimitCoefficients :
    ConnectedIrreducibleLimitCoefficientsStatement.{u,v,w} := by
  intro A _ _ _ _ _ G _ _ _ _ R _ _ μ _ t lam Δ π hlim hirr x _ ℓ hfin p hp
  obtain ⟨Θ, B, hΘ, hB, hnum⟩ := connectedLimitCharacterBound A G R μ t lam Δ π hlim hirr
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨r,hr,hint⟩ := InnerOrbital.weighted_character_integral_of_connected R μ d π Θ B hΘ hB hnum
  obtain ⟨C, _, hc⟩ := bifinite_bound_of_weighted_character R μ hI
    (R.zeroGroup_eq_top_of_isCompactCartan hlim.1)
    (R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1) π hirr
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim) Θ hΘ d r hr hint x ℓ hfin
  have hf : Continuous (fun g : R.zeroGroup => ℓ (π.action (g : G) x)) :=
    ℓ.continuous.comp (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  refine (polynomialXi_memLp d r hI μ hr p hp).of_le_mul (c := C) hf.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_pos (polynomialXi_pos d r _)]
  exact hc g

end Langlands.RealReductive
