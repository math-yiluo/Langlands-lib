import Langlands.Representation.RealReductive.FullSliceAverageTraceBound
import Langlands.Representation.RealReductive.ConnectedLimitCharacterBoundStatement
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.CartanShellDecay

/-! # From the uniform character estimate to bounds for bifinite coefficients -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Langlands.RealReductive
open RealReductiveGroup CompactCompression HarishChandraSchwartz

universe u v w

/-- The coefficient step of Knapp, Theorems 12.26(a) and 12.23, reduced to the
regular character estimate and the compact average of the inverse denominator. -/
def ConnectedLimitCoefficientReductionStatement : Prop :=
  ConnectedLimitCharacterBoundStatement.{u,v,w} →
  (∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] (R : RealReductiveGroup A G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    WeylDiscriminantCompactAverageStatement R) →
  ConnectedIrreducibleLimitCoefficientsStatement.{u,v,w}

section Estimate
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

local notation "K" => R.maximalCompact
private local instance : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isMaximalCompact.1

private theorem compact_average [m : MeasurableSpace K] [b : BorelSpace K]
    (havg : WeylDiscriminantCompactAverageStatement R) (hI : R.IsInnerType)
    (d : R.IwasawaCoordinates) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : R.zeroGroup ∂μ, (∫⁻ k : K,
      reciprocal (Real.sqrt |R.weylDiscriminant ((x : G) * (k : G))|) ∂normalizedHaar K) ≤
        ENNReal.ofReal (C * sphericalXi d x) := by
  have he := b.measurable_eq
  subst m
  exact havg hI d μ inferInstance

set_option maxHeartbeats 800000 in
/-- Every bifinite coefficient of an irreducible admissible Hilbert representation
on the full slice is bounded by a multiple of `Ξ` under the two character estimates. -/
theorem bifinite_bound_of_character (havg : WeylDiscriminantCompactAverageStatement R)
    (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (π : HilbertRepresentation.{v,w} G) (hirr : π.IsIrreducible)
    (hadm : IsAdmissibleLC π.action K) (Θ : R.zeroGroup → ℂ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (B : ℝ) (hB : 0 ≤ B) (hnum : ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B)
    (d : R.IwasawaCoordinates) (x : π.Space) (ℓ : π.Space →L[ℂ] ℂ)
    (hfin : IsKBifiniteFunction R (fun g => ℓ (π.action g x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖ℓ (π.action g x)‖ ≤ C * sphericalXi d g := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let ν := normalizedHaar K
  obtain ⟨M, hM, hm⟩ := compact_average R μ havg hI d
  obtain ⟨a, _, hf, he⟩ := exists_reproducing_average K ν π hadm x ℓ hfin
  let P := average K ν π a
  have ht : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖traceFunction π P g‖ ≤ C * sphericalXi d g := by
    refine ⟨‖a‖ * (B + 1) * M, by positivity, fun g => ?_⟩
    rw [mul_assoc (‖a‖ * (B + 1))]
    exact traceFunction_bound R π μ h₀ hs ν a hf Θ hΘ (B+1) (by positivity)
      (fun z hz => (hnum z hz).trans (by linarith)) (fun g => M * sphericalXi d g)
      (continuous_const.mul (continuous_sphericalXi d))
      (fun g => mul_nonneg hM (sphericalXi_pos d g).le) hm g
  have hw : HasCompactTranslateBounds (sphericalXi d) := by
    intro S T hS hT
    simpa using hasCompactTranslateBounds_sphericalWeight hI d (r := 0) le_rfl hS hT
  obtain ⟨C, hC, hc⟩ := coefficient_bound π ν a hirr P hf (average_apply K ν π a) hw ht x ℓ
  exact ⟨C, hC, fun g => by rw [← he g]; exact hc g⟩
end Estimate

/-- Use compact Cartan structure for the full slice and admissibility from the
translation construction. Apply the spherical function's `Lᵖ` bound. -/
theorem connectedLimitCoefficientReduction : ConnectedLimitCoefficientReductionStatement.{u,v,w} := by
  intro hchar havg A _ _ _ _ _ G _ _ _ _ R _ _ μ _ t lam Δ π hlim hirr x _ ℓ hfin p hp
  obtain ⟨Θ, B, hΘ, hB, hnum⟩ := hchar A G R μ t lam Δ π hlim hirr
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨C, _, hc⟩ := bifinite_bound_of_character R μ (havg A G R) hI
    (R.zeroGroup_eq_top_of_isCompactCartan hlim.1)
    (R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1) π hirr
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim) Θ hΘ B hB hnum d x ℓ hfin
  have hf : Continuous (fun g : R.zeroGroup => ℓ (π.action (g : G) x)) :=
    ℓ.continuous.comp (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  refine (sphericalXiLp A G R hI μ inferInstance d p hp).of_le_mul (c := C)
    hf.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_pos (sphericalXi_pos d _)]
  exact hc g

end Langlands.RealReductive
