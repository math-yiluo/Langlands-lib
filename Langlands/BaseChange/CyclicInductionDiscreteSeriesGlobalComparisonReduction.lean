import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonStatement
import Langlands.BaseChange.CyclicInductionGaloisTraceInvarianceStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.TraceDistributionHaarScaling

/-!
# The trace identity at a globalizing place from the Galois-averaged identity

This module proves that `CyclicInductionDiscreteSeriesGlobalComparisonStatement`
(Henniart–Herb 1995, §§8.2–8.11 and Lemma 8.13) follows from three statements: the
Galois-averaged identity `CyclicInductionDiscreteSeriesSpectralComparisonStatement`, the
invariance of traces under Galois conjugation on matching tests
`CyclicInductionGaloisTraceInvarianceStatement` (§4.4, Remark 2), and the local nonvanishing
`CyclicInductionDiscreteSeriesTraceNonvanishingStatement` (§8.12), together with the proved
regular transfer `cyclicInductionRegularTransfer` (Theorem 3.8). It also proves that
`κ`-matching is preserved by rescaling the Haar measures and the test functions. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange

open HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Scaling

variable {F : Type*} [Field F] [TopologicalSpace F] {n : ℕ}

/-- Rescaling the quotient measure by `c ≥ 0` rescales the `κ`-orbital integral by `c`. -/
theorem kappaOrbitalIntegral_smul_measure (κ : Fˣ →* Circle) (γ : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (c : ℝ≥0) (φ : GeneralLinear n F → ℂ) :
    kappaOrbitalIntegral κ γ (c • ν) φ = (c : ℂ) * kappaOrbitalIntegral κ γ ν φ := by
  unfold kappaOrbitalIntegral
  split_ifs with h
  · rw [weightedOrbitalIntegral, weightedOrbitalIntegral, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]
  · rw [mul_zero]

/-- Multiplying the function by a constant multiplies the `κ`-orbital integral by it. -/
theorem kappaOrbitalIntegral_const_smul (κ : Fˣ →* Circle) (γ : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (a : ℂ) (φ : GeneralLinear n F → ℂ) :
    kappaOrbitalIntegral κ γ ν (a • φ) = a * kappaOrbitalIntegral κ γ ν φ := by
  unfold kappaOrbitalIntegral
  split_ifs with h
  · rw [weightedOrbitalIntegral, weightedOrbitalIntegral, ← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [weightedOrbitFunction_mk, Pi.smul_apply, smul_eq_mul]
      ring
  · rw [mul_zero]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type*} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- If `φ` and `f` have `κ`-matching orbital integrals for the Haar measures `s • μG` and
`t • μH`, then `s • φ` and `t • f` have `κ`-matching orbital integrals for `μG` and `μH`. -/
theorem areKappaMatching_of_smul_measures {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle}
    {σ₀ : E ≃ₐ[F] E} {e₀ : E} {μG : Measure (GeneralLinear (m * d) F)}
    {μH : Measure (GeneralLinear m E)} {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    {φ : GeneralLinear (m * d) F → ℂ} {f : GeneralLinear m E → ℂ}
    (h : AreKappaMatching b κ σ₀ e₀ (s • μG) (t • μH) φ f) :
    AreKappaMatching b κ σ₀ e₀ μG μH ((s : ℂ) • φ) ((t : ℂ) • f) := by
  intro γ hreg μTH _ _ μTG _ _ νH νG hνH hνG hμT
  have h0 := h γ hreg μTH μTG (t • νH) (s • νG) (hνH.smul_ambient ht) (hνG.smul_ambient hs) hμT
  rw [kappaOrbitalIntegral_smul_measure, orbitalIntegral,
    twistedOrbitalIntegral_smul_measure, Complex.real_smul] at h0
  rw [kappaOrbitalIntegral_const_smul, orbitalIntegral, twistedOrbitalIntegral_const_smul]
  rw [← h0]

end Scaling

/-- The Galois-averaged trace identity, the invariance of traces under Galois conjugation on
matching tests and the local nonvanishing of §8.12 imply the trace identity of a discrete series
at a globalizing place, at the universes `u` of the base field, `v` of the extension field,
`uV` of the space of `π` and `uW` of the space of `τ`. -/
def CyclicInductionDiscreteSeriesGlobalComparisonFromSpectralStatement.{u, v, uV, uW} :
    Prop :=
  CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW} →
    CyclicInductionGaloisTraceInvarianceStatement.{u, v, uW} →
    CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW} →
    CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW}

/-- Henniart–Herb, §§8.2–8.13: the Galois average of the trace of `τ` is `d` times the trace of
`τ`; the local nonvanishing and the regular transfer exclude the alternative in which no
representation of `GL_{md}(F)` occurs; rescaling the Haar measures passes from the measures of
the Galois-averaged identity to all Haar measures, with the constant divided by `d`. -/
theorem cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral.{u, v, uV, uW} :
    CyclicInductionDiscreteSeriesGlobalComparisonFromSpectralStatement.{u, v, uV, uW} := by
  intro hcmp hgal hnonvan F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm K L _ _ _ _ _ σK hcyc hinf
    v₀ φ ψ hφ hφ' hψa hψσ hψ hinert κ hκc hκ b e₀ he₀ hσe₀ W _ _ τ hτirr hτ
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (m * d)
  have := LocalFieldTopology.generalLinear_secondCountableTopology E m
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  have hd : (d : ℂ) ≠ 0 := by
    have hrank : Module.finrank F E = d := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast (hrank ▸ hpos).ne'
  obtain ⟨μG₀, hμG₀, μH₀, hμH₀, hτσ, hcase⟩ :=
    hcmp F E σ₀ d m hσ hm K L σK hcyc hinf v₀ φ ψ hφ hφ' hψa hψσ hψ hinert κ hκc hκ b e₀ he₀
      hσe₀ W τ hτirr hτ
  -- The Galois average of the trace of `τ` at a matching regular test is `d` times its trace.
  have havg : ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (φ' : GeneralLinear (m * d) F → ℂ) (f : SchwartzBruhat (GeneralLinear m E)),
      (∀ h : GeneralLinear m E, f h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b m h)) →
      AreKappaMatching b κ σ₀ e₀ μG μH φ' f →
      ∑ j : Fin d, Character.distribution μH
          (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))
          (hτσ j) f =
        (d : ℂ) * Character.distribution μH τ hτ.isAdmissible f := by
    intro μG _ μH _ φ' f hfreg hmatch
    rw [Finset.sum_congr rfl fun (j : Fin d) _ =>
      hgal F E σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hσe₀ W τ hτirr hτ.isAdmissible μG μH φ' f hfreg
        hmatch (j : ℕ) (hτσ j)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases hcase with ⟨V, _, _, π, hπ, A, c, hirr, hunit, hgen, hA, hid⟩ | hzero
  · refine ⟨V, _, _, π, hπ, A, c / d, hirr, hunit, hgen, hA, ?_⟩
    intro μG _ μH _ φ' f hφreg hfreg hmatch
    obtain ⟨s, hs, rfl⟩ := exists_eq_smul_of_isHaarMeasure μG μG₀
    obtain ⟨t, ht, rfl⟩ := exists_eq_smul_of_isHaarMeasure μH μH₀
    have hmatch₀ := areKappaMatching_of_smul_measures hs ht hmatch
    have hfreg₀ : ∀ h : GeneralLinear m E, ((t : ℂ) • f) h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b m h) :=
      fun h hh => hfreg h (right_ne_zero_of_mul hh)
    have hφreg₀ : IsRegularSupported (((s : ℂ) • φ' : SchwartzBruhat _) :
        GeneralLinear (m * d) F → ℂ) :=
      fun g hg => hφreg g (right_ne_zero_of_mul hg)
    have h := hid ((s : ℂ) • φ') ((t : ℂ) • f) hφreg₀ hfreg₀ hmatch₀
    rw [havg μG₀ μH₀ _ _ hfreg₀ hmatch₀] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [distribution_smul_measure, twistedDistribution_smul_measure]
    field_simp
    linear_combination h
  · exfalso
    obtain ⟨f, hfreg, hfcomp, hfne⟩ :=
      hnonvan F E σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hσe₀ W τ hτirr hτ μH₀
    obtain ⟨φ', hφreg, hmatch⟩ :=
      (cyclicInductionRegularTransfer F E σ₀ d m hσ κ hκ b e₀ he₀ hσe₀ μG₀ μH₀).2 f hfreg
        hfcomp
    have h := hzero φ' f hφreg hfreg hmatch
    rw [havg μG₀ μH₀ _ f hfreg hmatch] at h
    exact hfne ((mul_eq_zero.mp h).resolve_left hd)

end Langlands.BaseChange
