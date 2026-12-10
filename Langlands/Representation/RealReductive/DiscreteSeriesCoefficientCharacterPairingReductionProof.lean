import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement

/-!
# Proof of the reduction of the pairing of discrete series coefficients with tempered characters

The integrability of `b Θ` for a normalized inverse coefficient `b` of a discrete series and a
regular character `Θ` of a tempered representation, and the vanishing of `∫ b Θ` when the
tempered representation is not a discrete series.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The Cartan length `σ` is continuous: it is the continuous function
`X ↦ √(tr (X† X))` of the `𝔭`-coordinate of the Cartan homeomorphism `K × 𝔭 ≃ G`. -/
theorem continuous_cartanLength : Continuous R.cartanLength := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := cartanDecomposition 𝔸 G R
  have key : R.cartanLength = (fun p : R.maximalCompact × R.pSpace =>
      Real.sqrt (LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸
        (R.dagger ((p.2 : R.lieAlgebra) : 𝔸) * ((p.2 : R.lieAlgebra) : 𝔸))))) ∘ Φ.symm := by
    funext g
    obtain ⟨p, rfl⟩ := Φ.surjective g
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [show Φ p = R.cartanMap p from congrFun hΦ p]
    exact R.cartanLength_cartanMap p.1 p.2
  rw [key]
  refine Continuous.comp ?_ Φ.symm.continuous
  have := IsModuleTopology.toContinuousAdd ℝ 𝔸
  have hσ : Continuous fun x : 𝔸 => R.dagger x :=
    IsModuleTopology.continuous_of_linearMap R.dagger.linear
  have hcoe : Continuous (fun p : R.maximalCompact × R.pSpace => ((p.2 : R.lieAlgebra) : 𝔸)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hmul : Continuous (fun ab : 𝔸 × 𝔸 => ab.1 * ab.2) :=
    IsModuleTopology.continuous_mul_of_finite ℝ 𝔸
  have htr : Continuous (fun x : 𝔸 => LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 x)) :=
    IsModuleTopology.continuous_of_linearMap
      ((LinearMap.trace ℝ 𝔸).comp (Algebra.lmul ℝ 𝔸).toLinearMap)
  exact (htr.comp (hmul.comp ((hσ.comp hcoe).prodMk hcoe))).sqrt

end RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- **Part (a) of S13.2**: the product of a normalized inverse coefficient of an irreducible
discrete series with a regular character function of an irreducible tempered representation
is integrable on `⁰G`. The coefficient is bounded by `C Ξ (1 + σ)^{-r}` for every `r` (S6.7),
and the character is integrable against that weight for some `r`. -/
theorem integrable_normalizedInverseCoefficient_mul_character
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hI4 : TemperedCharacterWeightIntegrableStatement.{u, v, w'} R)
    (hR : R.IsInnerType) (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (τ : HilbertRepresentation.{v, w'} G) (Θ : R.zeroGroup → ℂ)
    (hτ : τ.IsIrreducible) (htemp : IsTempered R τ μ)
    (hχτ : ∀ (a : R.splitComponent) (y : τ.Space), τ.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    (hΘ : IsRegularCharacterFunction τ χ μ Θ) :
    Integrable (fun g : R.zeroGroup => R.normalizedInverseCoefficient π x d g * Θ g) μ := by
  obtain ⟨dI⟩ := RealReductiveGroup.nonempty_iwasawaCoordinates R
  obtain ⟨r, hr, hint⟩ := hI4 hR dI μ hμ τ χ Θ hτ htemp hχτ hΘ
  obtain ⟨C, -, hbound⟩ :=
    norm_normalizedInverseCoefficient_le hdecay hR dI μ hμ π χ hπ hDS hχ hx r hr
  set w : R.zeroGroup → ℝ := fun g =>
    RealReductiveGroup.sphericalXi dI (g : G) * (1 + R.cartanLength (g : G)) ^ (-r) with hw
  have hwpos : ∀ g, 0 < w g := fun g =>
    mul_pos (RealReductiveGroup.sphericalXi_pos dI _)
      (Real.rpow_pos_of_pos (by linarith [R.cartanLength_nonneg (g : G)]) _)
  have hwcont : Continuous w := by
    refine ((RealReductiveGroup.continuous_sphericalXi dI).comp continuous_subtype_val).mul ?_
    exact (continuous_const.add
      ((RealReductiveGroup.continuous_cartanLength R).comp continuous_subtype_val)).rpow_const
      fun g => Or.inl (by
        show 1 + R.cartanLength (g : G) ≠ 0
        linarith [R.cartanLength_nonneg (g : G)])
  set b := R.normalizedInverseCoefficient π x d with hb
  have hq : Continuous (fun g => b g / (w g : ℂ)) :=
    (continuous_normalizedInverseCoefficient π x d).div
      (Complex.continuous_ofReal.comp hwcont) fun g => by exact_mod_cast (hwpos g).ne'
  have hqb : ∀ g, ‖b g / (w g : ℂ)‖ ≤ C := fun g => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hwpos g).le,
      div_le_iff₀ (hwpos g)]
    exact hbound g
  have hprod := hint.bdd_mul hq.aestronglyMeasurable (Filter.Eventually.of_forall hqb)
  refine hprod.congr (Filter.Eventually.of_forall fun g => ?_)
  have hw0 : (w g : ℂ) ≠ 0 := by exact_mod_cast (hwpos g).ne'
  simp only [hw] at hw0 ⊢
  field_simp

variable (R) in
/-- **Reduction of S13.2.** Part (a) is
`integrable_normalizedInverseCoefficient_mul_character`; part (b) is the contrapositive of
`isDiscreteSeries_of_integral_ne_zero`, with Iwasawa coordinates from
`RealReductiveGroup.nonempty_iwasawaCoordinates`. -/
theorem discreteSeriesCoefficientCharacterPairingReduction :
    DiscreteSeriesCoefficientCharacterPairingReductionStatement.{u, v, w, w'} R := by
  intro hdecay hI4 hI5 hXi hR μ hμ π χ _ω hπ hDS hχ _hω x d hx b τ Θ hτ htemp hχτ hΘ
  refine ⟨integrable_normalizedInverseCoefficient_mul_character hdecay hI4 hR μ hμ π χ hπ hDS
    hχ hx τ Θ hτ htemp hχτ hΘ, fun hnot => ?_⟩
  by_contra hne
  obtain ⟨dI⟩ := RealReductiveGroup.nonempty_iwasawaCoordinates R
  exact hnot (isDiscreteSeries_of_integral_ne_zero hdecay hI5 hXi hR dI μ hμ π χ hπ hDS hχ hx
    τ Θ hτ htemp hχτ hΘ hne)

end Langlands.RealReductive
