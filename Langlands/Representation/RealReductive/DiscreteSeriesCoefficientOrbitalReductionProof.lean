import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalReductionStatement
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-!
# Proof of the reduction of the orbital integrals of discrete series coefficients

The three parts of `DiscreteSeriesCoefficientOrbitalStatement` for a normalized inverse
coefficient `b` of a discrete series, from the decay of its coefficients, the existence
statement for the discrete series, and the orbital and conjugation integrals of the weight
`Ξ (1 + σ)^{-r}` and of square-integrable `Z(𝔤_ℂ)`-finite coefficients.
-/

noncomputable section

open MeasureTheory ComplexConjugate
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open Langlands.TraceFormula (twistedOrbitFunction)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Part (a) of S13.3 from S6.7 and the weight convergence at regular elements. -/
theorem integrable_orbit_normalizedInverseCoefficient
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hI1 : RegularOrbitalWeightIntegrableStatement R) (hR : R.IsInnerType)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (γ : R.zeroGroup) (hγ : R.IsRegular (γ : G)) (measures : OrbitalMeasureData μ γ) :
    Integrable (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
      (R.normalizedInverseCoefficient π x d)) measures.quotient := by
  obtain ⟨dI⟩ := R.nonempty_iwasawaCoordinates
  obtain ⟨r, hr, hint⟩ := hI1 hR dI μ hμ γ hγ
  obtain ⟨C, -, hC⟩ :=
    norm_normalizedInverseCoefficient_le hdecay hR dI μ hμ π χ hπ hDS hχ hx r hr
  exact integrable_twistedOrbitFunction_of_norm_le
    (w := fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G) *
      (1 + R.cartanLength (g : G)) ^ (-r))
    (continuous_normalizedInverseCoefficient π x d) hC (hint measures)

/-- Part (b) of S13.3 from S6.7 and the conjugation integrals on the elliptic regular set. -/
theorem elliptic_normalizedInverseCoefficient
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R)
    (hI2 : EllipticOrbitalWeightStatement R) (hR : R.IsInnerType)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d) :
    let b := R.normalizedInverseCoefficient π x d
    let V : Set R.zeroGroup := {y | R.IsEllipticRegular (y : G)}
    let kernel := fun (x y : R.zeroGroup) => b (x⁻¹ * y⁻¹ * x)
    (∀ y ∈ V, Integrable (fun x => kernel x y) μ) ∧
      (∀ C ⊆ V, IsCompact C → ∃ M : ℝ, ∀ y ∈ C, (∫ x, ‖kernel x y‖ ∂μ) ≤ M) ∧
      ContinuousOn (fun y => ∫ x, kernel x y ∂μ) V := by
  intro b V kernel
  obtain ⟨dI⟩ := R.nonempty_iwasawaCoordinates
  have hI := hI2 hR dI μ hμ
  simp only at hI
  obtain ⟨⟨r, hr, hint, hbdd⟩, hcont⟩ := hI
  obtain ⟨Cb, hCb, hC⟩ :=
    norm_normalizedInverseCoefficient_le hdecay hR dI μ hμ π χ hπ hDS hχ hx r hr
  have hbc : Continuous b := continuous_normalizedInverseCoefficient π x d
  have hker (x y : R.zeroGroup) : kernel x y = conj (b (x⁻¹ * y * x)) := by
    have : x⁻¹ * y⁻¹ * x = (x⁻¹ * y * x)⁻¹ := by group
    simp only [kernel, this]
    exact normalizedInverseCoefficient_inv hDS.1 _ _ _
  have hnorm (x y : R.zeroGroup) : ‖kernel x y‖ = ‖b (x⁻¹ * y * x)‖ := by
    rw [hker, RCLike.norm_conj]
  have hkc (y : R.zeroGroup) : Continuous fun x => kernel x y :=
    hbc.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  refine ⟨fun y hy => ?_, fun C hCV hCc => ?_, ?_⟩
  · have h := (integrable_conj_of_norm_le hbc hC (hint y hy)).1
    exact h.norm.mono' (hkc y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hnorm x y).le)
  · obtain ⟨M, hM⟩ := hbdd C hCV hCc
    refine ⟨Cb * M, fun y hy => ?_⟩
    have h := (integrable_conj_of_norm_le hbc hC (hint y (hCV hy))).2
    calc (∫ x, ‖kernel x y‖ ∂μ) = ∫ x, ‖b (x⁻¹ * y * x)‖ ∂μ := by
          simp only [hnorm]
      _ ≤ Cb * ∫ x, RealReductiveGroup.sphericalXi dI ((x⁻¹ * y * x : R.zeroGroup) : G) *
            (1 + R.cartanLength ((x⁻¹ * y * x : R.zeroGroup) : G)) ^ (-r) ∂μ := h
      _ ≤ Cb * M := mul_le_mul_of_nonneg_left (hM y hy) hCb
  · have hb := hcont b hbc (fun s hs =>
      nu_normalizedInverseCoefficient_lt_top hdecay hR dI μ hμ π χ hπ hDS hχ hx s hs)
    have heq : (fun y => ∫ x, kernel x y ∂μ) = fun y => conj (∫ x, b (x⁻¹ * y * x) ∂μ) := by
      funext y
      simp only [hker]
      exact integral_conj
    rw [heq]
    exact Complex.continuous_conj.comp_continuousOn hb

/-- Part (c) of S13.3 from S6.1 and the vanishing of the orbital integrals of
square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients at nonelliptic regular elements:
`b = d · conj ⟪x, π(·) x⟫` on `⁰G`, and `x` is a `Z(𝔤_ℂ)`-finite vector of the
Harish-Chandra module of `π` since `π` has an infinitesimal character. -/
theorem orbitalIntegralOn_normalizedInverseCoefficient_eq_zero
    (hDSE : DiscreteSeriesExistenceStatement.{u, v, w} R)
    (hI3 : SquareIntegrableCoefficientSelbergStatement.{u, v, w} R) (hR : R.IsInnerType)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (γ : R.zeroGroup) (hγ : R.IsRegular (γ : G)) (hne : ¬ R.IsEllipticRegular (γ : G))
    (measures : OrbitalMeasureData μ γ) :
    orbitalIntegralOn measures (R.normalizedInverseCoefficient π x d) = 0 := by
  obtain ⟨hxK, hx1, -, -⟩ := hx
  have hcont := continuous_inv_of_action_eq_smul π χ hχ hx1
  obtain ⟨ρ, dπ, hHC, hinf⟩ := (hDSE hR μ hμ).2 π
    ⟨hπ, hDS, χ⁻¹, hcont, fun a y => by rw [hχ, MonoidHom.inv_apply]⟩
  have hadm := R.isAdmissible_of_isIrreducible_of_scalar hR π hπ hDS.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  have hxHC : x ∈ harishChandraSpace R π.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    exact hxK
  have hZ : IsEnvelopingCenterFinite R dπ ⟨x, hxHC⟩ := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ {(⟨x, hxHC⟩ : harishChandraSpace R π.toFrechet)}) ?_
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := hinf z z.2
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    change _ = UniversalEnvelopingAlgebra.lift ℂ dπ (z : _) ⟨x, hxHC⟩
    rw [show UniversalEnvelopingAlgebra.lift ℂ dπ (z : _) = _ from hc,
      Module.algebraMap_end_apply]
  have h0 := hI3 hR μ hμ π (fun k v w => hDS.1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ v w)
    dπ hHC.2.1 x hxK x hxHC hZ (hDS.2 x hxK x hxK) γ hγ hne measures
  have hb : R.normalizedInverseCoefficient π x d =
      fun g : R.zeroGroup => (d : ℂ) * conj ⟪x, π.action (g : G) x⟫_ℂ := by
    funext g
    have h := normalizedInverseCoefficient_inv hDS.1 x d g⁻¹
    rw [inv_inv] at h
    rw [h]
    simp [RealReductiveGroup.normalizedInverseCoefficient]
  have hfun : twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
      (R.normalizedInverseCoefficient π x d) = fun q => (d : ℂ) * conj
        (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
          (fun g : R.zeroGroup => ⟪x, π.action (g : G) x⟫_ℂ) q) := by
    funext q
    refine Quotient.inductionOn q fun y => ?_
    rw [hb]
    rfl
  unfold orbitalIntegralOn at h0 ⊢
  simp only [Langlands.TraceFormula.orbitalIntegral,
    Langlands.TraceFormula.twistedOrbitalIntegral] at h0 ⊢
  rw [hfun, integral_const_mul, integral_conj, h0, map_zero, mul_zero]

variable (R) in
/-- **Reduction of S13.3.** The three parts are
`integrable_orbit_normalizedInverseCoefficient`, `elliptic_normalizedInverseCoefficient` and
`orbitalIntegralOn_normalizedInverseCoefficient_eq_zero`. -/
theorem discreteSeriesCoefficientOrbitalReduction :
    DiscreteSeriesCoefficientOrbitalReductionStatement.{u, v, w} R := by
  intro hdecay hDSE hI1 hI2 hI3 hR μ hμ π χ _ω hπ hDS hχ _hω x d hx b V kernel
  exact ⟨fun γ hγ measures => integrable_orbit_normalizedInverseCoefficient hdecay hI1 hR μ hμ
      π χ hπ hDS hχ hx γ hγ measures,
    elliptic_normalizedInverseCoefficient hdecay hI2 hR μ hμ π χ hπ hDS hχ hx,
    fun γ hγ hne measures => orbitalIntegralOn_normalizedInverseCoefficient_eq_zero hDSE hI3 hR
      μ hμ π χ hπ hDS hχ hx γ hγ hne measures⟩

end Langlands.RealReductive
