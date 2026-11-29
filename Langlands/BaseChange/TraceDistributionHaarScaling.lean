import Langlands.BaseChange.TwistedCharacter
import Langlands.BaseChange.RegularTransferMeasures

/-!
# Trace distributions and concordance under a change of Haar measures

Rescaling a Haar measure by a factor `c ≥ 0` rescales the algebraic integral, the integrated
action, the twisted distribution `tr (ρ(f) ∘ A)` and the distribution character `tr ρ(f)` by
`c`. Rescaling an ambient measure and a quotient measure by the same nonzero factor keeps them
compatible, so concordance of test functions for rescaled Haar measures is concordance of
rescaled test functions for the original measures. Two Haar measures on a second countable
locally compact group differ by a nonzero factor.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.HarmonicAnalysis.AlgebraicIntegral

variable {X : Type*} [MeasurableSpace X] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Rescaling the measure by `c ≥ 0` rescales the algebraic integral by `c`. -/
theorem integral_smul_measure (c : ℝ≥0) (μ : Measure X) (f : SimpleFunc X V) :
    integral (c • μ) f = (c : ℂ) • integral μ f := by
  simp only [integral, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  push_cast
  ring

end Langlands.HarmonicAnalysis.AlgebraicIntegral

namespace Langlands.Hecke

open HarmonicAnalysis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [OpensMeasurableSpace G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Rescaling the measure by `c ≥ 0` rescales the integrated action by `c`. -/
theorem integratedAction_smul_measure (c : ℝ≥0) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (f : SchwartzBruhat G) :
    integratedAction (c • μ) ρ hρ f = (c : ℂ) • integratedAction μ ρ hρ f := by
  ext v
  rw [integratedAction_apply, LinearMap.smul_apply, integratedAction_apply,
    AlgebraicIntegral.integral_smul_measure]

/-- Rescaling the measure by `c ≥ 0` is the same as rescaling the test function by `c`. -/
theorem integratedAction_smul_measure_eq (c : ℝ≥0) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (f : SchwartzBruhat G) :
    integratedAction (c • μ) ρ hρ f = integratedAction μ ρ hρ ((c : ℂ) • f) := by
  rw [integratedAction_smul_measure, map_smul]

end Langlands.Hecke

namespace Langlands.BaseChange

open HarmonicAnalysis Langlands.TraceFormula Langlands.QuotientIntegration

section DistributionScaling

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- Rescaling the Haar measure by `c ≥ 0` rescales the twisted distribution by `c`. -/
theorem twistedDistribution_smul_measure (c : ℝ≥0) (A : Module.End ℂ V)
    (f : SchwartzBruhat G) :
    twistedDistribution (c • μ) ρ hρ A f = (c : ℂ) * twistedDistribution μ ρ hρ A f := by
  have h : Character.finiteRankIntegratedAction (c • μ) ρ hρ f =
      Character.finiteRankIntegratedAction μ ρ hρ ((c : ℂ) • f) := by
    apply Subtype.ext
    rw [Character.finiteRankIntegratedAction_coe, Character.finiteRankIntegratedAction_coe]
    exact Hecke.integratedAction_smul_measure_eq c μ ρ hρ.1 f
  rw [twistedDistribution_apply, twistedDistribution_apply]
  simp only [h]
  have h2 := (twistedDistribution μ ρ hρ A).map_smul (c : ℂ) f
  rw [twistedDistribution_apply, twistedDistribution_apply] at h2
  rw [h2, smul_eq_mul]

/-- Rescaling the Haar measure by `c ≥ 0` rescales the distribution character by `c`. -/
theorem distribution_smul_measure (c : ℝ≥0) (f : SchwartzBruhat G) :
    Character.distribution (c • μ) ρ hρ f = (c : ℂ) * Character.distribution μ ρ hρ f := by
  rw [← twistedDistribution_one, ← twistedDistribution_one]
  exact twistedDistribution_smul_measure μ ρ hρ c 1 f

end DistributionScaling

end Langlands.BaseChange

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {H : Subgroup G}
  [MeasurableSpace H] [MeasurableMul H]
  {μG : Measure G} {μH : Measure H} [μH.IsMulRightInvariant]
  [MeasurableSpace (LeftQuotient H)]
  {ν : Measure (LeftQuotient H)}

/-- Rescaling the ambient measure and the quotient measure by the same nonzero `c` keeps
compatibility. -/
theorem IsCompatible.smul_ambient (h : IsCompatible H μG μH ν) {c : ℝ≥0} (hc : c ≠ 0) :
    IsCompatible H (c • μG) μH (c • ν) where
  nonzero := by
    rw [Ne, smul_eq_zero, not_or]
    exact ⟨by exact_mod_cast hc, h.nonzero⟩
  regular := by
    have := h.regular
    infer_instance
  right_invariant g := (h.right_invariant g).smul_measure c
  averaging_integrable f hf hfc := (h.averaging_integrable f hf hfc).smul_measure_nnreal
  integral_formula f hf hfc := by
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, h.integral_formula f hf hfc]

end Langlands.QuotientIntegration

namespace Langlands.BaseChange

open HarmonicAnalysis Langlands.TraceFormula Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace

section ConcordanceScaling

variable {Θ : Type*} {G : Type*} [Group G] [FunLike Θ G G] [MonoidHomClass Θ G G]

/-- Scaling the function scales the twisted orbital integral. -/
theorem twistedOrbitalIntegral_const_smul (θ : Θ) (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (c : ℂ) (f : G → ℂ) :
    twistedOrbitalIntegral θ δ ν (c • f) = c * twistedOrbitalIntegral θ δ ν f := by
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, ← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
variable {E : Type*} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
variable {n l : ℕ} {σ : E ≃ₐ[F] E}
variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- If `φ` and `f` are concordant for the Haar measures `s • μF` and `t • μE`, then `t • φ`
and `s • f` are concordant for `μF` and `μE`. -/
theorem areConcordant_of_smul_measures {μF : Measure (GeneralLinear n F)}
    {μE : Measure (GeneralLinear n E)} {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    {φ : GeneralLinear n E → ℂ} {f : GeneralLinear n F → ℂ}
    (h : AreConcordant σ l (s • μF) (t • μE) φ f) :
    AreConcordant σ l μF μE ((t : ℂ) • φ) ((s : ℂ) • f) := by
  constructor
  · intro γ hreg hnorm μγ _ _ νγ hνγ
    have h0 := h.1 γ hreg hnorm μγ (s • νγ) (hνγ.smul_ambient hs)
    rw [orbitalIntegral, twistedOrbitalIntegral_smul_measure] at h0
    rw [orbitalIntegral, twistedOrbitalIntegral_const_smul]
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    have h1 : twistedOrbitalIntegral (MonoidHom.id (GeneralLinear n F)) γ νγ f = 0 := by
      rcases smul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 hs'
      · exact h2
    rw [h1, mul_zero]
  · intro δ γ ha hreg μδ _ _ μγ _ _ νδ νγ hνδ hνγ hμ
    have h0 := h.2 δ γ ha hreg μδ μγ (t • νδ) (s • νγ) (hνδ.smul_ambient ht)
      (hνγ.smul_ambient hs) hμ
    rw [sigmaOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral_smul_measure,
      twistedOrbitalIntegral_smul_measure] at h0
    rw [sigmaOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral_const_smul,
      twistedOrbitalIntegral_const_smul]
    rw [Complex.real_smul, Complex.real_smul] at h0
    exact_mod_cast h0

end ConcordanceScaling

/-- Two Haar measures on a second countable locally compact group differ by a nonzero
nonnegative real factor. -/
theorem exists_eq_smul_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ μ₀ : Measure G) [μ.IsHaarMeasure] [μ₀.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • μ₀ := by
  refine ⟨Measure.haarScalarFactor μ μ₀, ?_, Measure.isMulLeftInvariant_eq_smul μ μ₀⟩
  intro hc
  have h := Measure.isMulLeftInvariant_eq_smul μ μ₀
  rw [hc, zero_smul] at h
  exact (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) (by rw [h]; rfl)

end Langlands.BaseChange
