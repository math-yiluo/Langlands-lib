import Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingStatement
import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement
import Langlands.BaseChange.KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues
import Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction

/-!
# Nonvanishing of induced `κ`-twisted characters on the regular set from two inputs

`InducedKappaTwistedCharacterNonvanishingFromInputsStatement` states that
`KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement` (local integrability of `κ`-twisted characters
of irreducible representations, Henniart–Lemaire 2010, 2.7) and
`InducedKappaTwistedTraceDecompositionStatement` (the induced `κ`-twisted trace is a combination
of irreducible `κ`-twisted traces with a nonzero coefficient) imply
`InducedKappaTwistedCharacterNonvanishingStatement`, and
`inducedKappaTwistedCharacterNonvanishingFromInputs` proves it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u uV

/-- Local integrability of `κ`-twisted characters of irreducible representations, on spaces in
`Type (max u uV)`, together with the decomposition of the induced `κ`-twisted trace into
irreducible `κ`-twisted traces with a nonzero coefficient, implies that the induced `κ`-twisted
trace does not vanish on the Schwartz–Bruhat functions supported in the regular semisimple
set. -/
def InducedKappaTwistedCharacterNonvanishingFromInputsStatement : Prop :=
  KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, max u uV} →
    InducedKappaTwistedTraceDecompositionStatement.{u, uV} →
      InducedKappaTwistedCharacterNonvanishingStatement.{u, uV}

/-- Proof of `InducedKappaTwistedCharacterNonvanishingFromInputsStatement`. Write the induced
twisted trace as `∑ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)` with `c_{i₀} ≠ 0` and represent each `tr(ρᵢ(φ) ∘ A'ᵢ)` by
a locally integrable function `Θᵢ`. The induced trace is integration against `Θ = ∑ cᵢ Θᵢ`. A
test function `f₀` with `tr(ρᵢ(f₀) ∘ A'ᵢ) = [i = i₀]` has induced trace `c_{i₀} ≠ 0`, so `Θ` is not
almost everywhere zero; since the singular set is null, `Θ(δ) ≠ 0` at some regular semisimple
`δ`, near which every `Θᵢ`, hence `Θ`, is constant. The indicator of a small compact open
neighbourhood of `δ` inside the open regular set has nonzero induced trace. -/
theorem inducedKappaTwistedCharacterNonvanishingFromInputs :
    InducedKappaTwistedCharacterNonvanishingFromInputsStatement.{u, uV} := by
  intro hJ1 hJ3 F _ _ _ _ _ n hn B κ hκ V _ _ π hπ A hA hirr
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro μ _
  obtain ⟨k, W, _, _, ρ, hρ, A', c, hirrρ, hA', hne, ⟨i₀, hci₀⟩, hdec⟩ :=
    hJ3 F n hn B κ hκ V π hπ A hA hirr
  choose Θ hΘ hloc using fun i => hJ1 F n hn κ (ρ i) (hρ i) (hirrρ i) (A' i) (hA' i)
  let D := twistedDistribution μ ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
    (isAdmissible_normalizedProductInduced B π hπ) (inducedKappaIntertwiner B κ hκ π A hA)
  let Θs : GeneralLinear n F → ℂ := fun x => ∑ i, c i * Θ i x
  have hD : ∀ φ : SchwartzBruhat (GeneralLinear n F), D φ = ∫ x, φ x * Θs x ∂μ := by
    intro φ
    have hint : ∀ i, Integrable (fun x => c i * (φ x * Θ i x)) μ := fun i =>
      ((hΘ i μ).1.integrable_smul_left_of_hasCompactSupport φ.continuous
        φ.hasCompactSupport).const_mul (c i)
    calc D φ = ∑ i, c i * twistedDistribution μ (ρ i) (hρ i) (A' i) φ := hdec μ φ
      _ = ∑ i, ∫ x, c i * (φ x * Θ i x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hΘ i μ).2 φ, integral_const_mul]
      _ = ∫ x, ∑ i, c i * (φ x * Θ i x) ∂μ :=
        (integral_finsetSum _ fun i _ => hint i).symm
      _ = ∫ x, φ x * Θs x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Θs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨f₀, hf₀⟩ := exists_twistedDistribution_test_values_of_character μ ρ hρ hirrρ hne
    (fun g => (κ (GeneralLinear.determinant g) : ℂ)) (fun _ => Circle.coe_ne_zero _) A'
    (fun i => (hA' i).1) (fun i g => (hA' i).2 g) (fun i => if i = i₀ then 1 else 0)
  have hDf₀ : D f₀ = c i₀ := by
    rw [show D f₀ = _ from hdec μ f₀]
    simp [hf₀]
  obtain ⟨hRopen, hRnull⟩ := regularSemisimpleOpenConull F n
  have hex : ∃ δ, IsRegularSemisimple δ ∧ Θs δ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hae : Θs =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun x hx hreg => hx (hcon x hreg)) (hRnull μ)
    have h₀ := hD f₀
    rw [hDf₀, integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx])] at h₀
    exact hci₀ h₀
  obtain ⟨δ, hδ, hΘδ⟩ := hex
  have hconst : ∀ᶠ x in nhds δ, Θs x = Θs δ := by
    filter_upwards [Filter.eventually_all.2 fun i => hloc i δ hδ] with x hx
    simp only [Θs, hx]
  have hval : HasLocalValue μ D δ (Θs δ) := by
    obtain ⟨U, hUΘ, hU, hδU⟩ := eventually_nhds_iff.mp hconst
    refine ⟨U, hU, hδU, fun φ hφ => ?_⟩
    rw [hD, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : φ y = 0
    · simp [hy]
    · change φ y * Θs y = Θs δ * φ y
      rw [hUΘ y (hφ hy), mul_comm]
  obtain ⟨φ, hφR, hφ⟩ := exists_support_subset_ne_zero_of_hasLocalValue hval hΘδ hRopen hδ
  exact ⟨φ, fun x hx => hφR hx, hφ⟩

end Langlands.BaseChange
