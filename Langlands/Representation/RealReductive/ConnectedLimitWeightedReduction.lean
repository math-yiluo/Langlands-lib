import Langlands.Representation.RealReductive.SmoothedCharacterTest
import Langlands.Representation.RealReductive.SmoothedCompressionTrace
import Langlands.Representation.RealReductive.WeylDiscriminantWeightIntegrableStatement
import Langlands.Representation.RealReductive.ConnectedLimitCharacterBoundStatement
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist

/-! # From weighted character integrability to bifinite coefficients -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Langlands.RealReductive
open RealReductiveGroup CompactCompression HarishChandraSchwartz

universe u v w

/-- The uniform character estimate and the geometric weighted integral imply
integrability of the bifinite coefficients of irreducible connected limits. -/
def ConnectedLimitWeightedReductionStatement : Prop :=
  ConnectedLimitCharacterBoundStatement.{u,v,w} →
  (∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] (R : RealReductiveGroup A G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    WeylDiscriminantWeightIntegrableStatement R) →
  ConnectedIrreducibleLimitCoefficientsStatement.{u,v,w}

section Estimate
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

local notation "K" => R.maximalCompact
private local instance : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isMaximalCompact.1

/-- The reciprocal is infinite on the singular set, so a positive numerator
constant works even there. -/
theorem exists_weighted_character_integral (hgeo : WeylDiscriminantWeightIntegrableStatement R)
    (hI : R.IsInnerType) (d : R.IwasawaCoordinates) (Θ : R.zeroGroup → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hnum : ∀ x : R.zeroGroup, R.IsRegular (x : G) →
      Real.sqrt |R.weylDiscriminant (x : G)| * ‖Θ x‖ ≤ B) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫⁻ y : R.zeroGroup, ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ∂μ) < ∞ := by
  obtain ⟨r, hr, hint⟩ := hgeo hI d μ inferInstance
  refine ⟨r, hr, lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint :
    ENNReal.ofReal (B + 1) * _ < ∞)⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [mul_left_comm]
  refine mul_le_mul_right (enorm_le_reciprocal (Real.sqrt_nonneg _) (by positivity) _ ?_) _
  intro hx
  exact (hnum x (fun he => hx (by simp [he]))).trans (by linarith)

/-- The weighted integral of the character suffices on a full slice. -/
theorem bifinite_bound_of_weighted_character (hI : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (π : HilbertRepresentation.{v,w} G) (hirr : π.IsIrreducible)
    (hadm : IsAdmissibleLC π.action K) (Θ : R.zeroGroup → ℂ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (d : R.IwasawaCoordinates) (r : ℝ) (hr : 0 ≤ r)
    (hint : (∫⁻ y : R.zeroGroup, ENNReal.ofReal (XiLocalization.weight d r y) * ‖Θ y‖ₑ ∂μ) < ∞)
    (x : π.Space) (ℓ : π.Space →L[ℂ] ℂ)
    (hfin : IsKBifiniteFunction R (fun g => ℓ (π.action g x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖ℓ (π.action g x)‖ ≤ C * polynomialXi d r g := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let ν := normalizedHaar K
  obtain ⟨a, _, hf, he⟩ := exists_reproducing_average K ν π hadm x ℓ hfin
  let P := average K ν π a
  obtain ⟨C,hC,hc⟩ := coefficient_bound_of_smoothed π ν a R μ hirr P hf (average_apply K ν π a)
    h₀ hs (polynomialXi_translate d r hI hr) (smoothedTrace_bound R d r hI h₀ hs a π μ hr Θ hΘ hint) x ℓ
  exact ⟨C,hC,fun g => by rw [← he g]; exact hc g⟩
end Estimate

/-- Apply the smoothed trace criterion and the shell estimates for `polynomialXi`. -/
theorem connectedLimitWeightedReduction : ConnectedLimitWeightedReductionStatement.{u,v,w} := by
  intro hchar hgeo A _ _ _ _ _ G _ _ _ _ R _ _ μ _ t lam Δ π hlim hirr x _ ℓ hfin p hp
  obtain ⟨Θ, B, hΘ, hB, hnum⟩ := hchar A G R μ t lam Δ π hlim hirr
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨r,hr,hint⟩ := exists_weighted_character_integral R μ (hgeo A G R) hI d Θ B hB hnum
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
