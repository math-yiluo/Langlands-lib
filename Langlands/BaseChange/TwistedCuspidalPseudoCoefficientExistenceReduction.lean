import Langlands.BaseChange.ProperInducedVanishingOrbitalStatement
import Langlands.BaseChange.SigmaEllipticOrbitalNonvanishing
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement
import Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceStatement
import Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting
import Langlands.BaseChange.TwistedProperInducedPseudoCoefficient

/-!
# σ-elliptic twisted pseudo-coefficients: a reduction

For a cyclic field extension `E/F` of nonarchimedean local fields of characteristic zero, the
module proves that `TwistedCuspidalPseudoCoefficientExistenceStatement` follows from three
statements:

* `TwistedTracePaleyWienerStatement`, which together with
  `twistedPseudoCoefficientSpectrumSplitting` gives a twisted pseudo-coefficient whose twisted
  traces vanish on the irreducible properly induced representations (clauses (a) and (b),
  Henniart–Lemaire 2011, II.5.13 and its Remarque).
* `ProperInducedVanishingOrbitalStatement`, by which that vanishing forces the σ-orbital
  integrals to vanish off the σ-elliptic set (clause (c), Henniart–Lemaire 2011, II.5.14,
  Proposition 2 (2), and Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (ii)).
* `TwistedCharacterLocalIntegrabilityStatement`, whose twisted character function turns the
  twisted trace `1` into a nonzero integral, from which
  `exists_isOpen_sigmaElliptic_sigmaOrbitalIntegral_ne_zero` gives clause (d).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u v uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- `TwistedCuspidalPseudoCoefficientExistenceStatement` follows from the twisted trace
Paley–Wiener theorem, the vanishing off the σ-elliptic set of the σ-orbital integrals of test
functions killing properly induced twisted characters, and the local integrability of
twisted characters, at the same universe parameters
(Henniart–Lemaire 2011, II.5.13–II.5.14, and Arthur–Clozel 1989, Chapter 1,
Lemma 2.12). -/
def TwistedCuspidalPseudoCoefficientExistenceReductionStatement : Prop :=
  TwistedTracePaleyWienerStatement.{u, v, uW} →
    ProperInducedVanishingOrbitalStatement.{u, v, uW} →
      TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
        TwistedCuspidalPseudoCoefficientExistenceStatement.{u, v, uW}

/-- Proof of `TwistedCuspidalPseudoCoefficientExistenceReductionStatement`. Twisted trace
Paley–Wiener and spectral splitting give `φ` with clauses (a) and (b)
via `twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting`.
Proper-induced vanishing applied to `φ` and (b) gives (c).
For (d), the twisted character function `Θ` of `(τ, A)` is
locally integrable, invariant under σ-conjugation at σ-regular elements, and
`∫ φ Θ dμ = tr(τ(φ) ∘ A) = 1`, so `exists_isOpen_sigmaElliptic_sigmaOrbitalIntegral_ne_zero`
applies. -/
theorem twistedCuspidalPseudoCoefficientExistenceReduction :
    TwistedCuspidalPseudoCoefficientExistenceReductionStatement.{u, v, uW} := by
  intro hPW hgeom hint F _ _ _ _ _ E _ _ _ _ _ σ l hE n hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have : Module.Finite F E := hE.1
  have := generalLinear_t2Space_of_finite F E (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  intro W _ _ τ hτ hdisc χ hχ A μ _
  -- (a) and (b)
  obtain ⟨φ, ha, hb⟩ := twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting
    hPW twistedPseudoCoefficientSpectrumSplitting F E σ l hE (r + 1) hn W τ hτ hdisc χ hχ A μ
  -- (c)
  have hc : SigmaOrbitalIntegralsVanishOffElliptic σ l μ ⇑φ := hgeom F E σ l r hE μ φ hb
  -- (d)
  obtain ⟨Θ, hΘ, hloc⟩ := hint F E σ l (r + 1) hE τ hτ hdisc.2.1 A
  have hA : ∀ g : GeneralLinear (r + 1) E, A.toLinearMap ∘ₗ τ g =
      τ ((entrywiseAut σ (r + 1)).toMonoidHom g) ∘ₗ A.toLinearMap :=
    fun g => A.comp_apply_eq g
  have hinv : ∀ δ : GeneralLinear (r + 1) E, IsSigmaRegular σ l δ →
      ∀ x : GeneralLinear (r + 1) E, Θ (x⁻¹ * δ * entrywiseAut σ (r + 1) x) = Θ δ := by
    intro δ hδ x
    have hδ' : IsSigmaRegular σ l (x⁻¹ * δ * entrywiseAut σ (r + 1) x) := by
      obtain ⟨γ, hδγ, hγ⟩ := hδ
      refine ⟨γ, ?_, hγ⟩
      simpa using hδγ.twistedConj hE.pow_eq_one x 1
    have h1 := (hΘ.hasTwistedCharacterValue (hloc δ hδ)).twistedConj hA x⁻¹
    have heq : x⁻¹ * δ * ((entrywiseAut σ (r + 1)).toMonoidHom x⁻¹)⁻¹ =
        x⁻¹ * δ * entrywiseAut σ (r + 1) x := by
      simp
    rw [heq] at h1
    exact (hΘ.hasTwistedCharacterValue (hloc _ hδ')).unique h1
  have hint₁ : Integrable (fun g => φ g * Θ g) μ := by
    have h₁ := ((hΘ μ).1).integrable_smul_left_of_hasCompactSupport φ.continuous
      φ.hasCompactSupport
    simpa only [smul_eq_mul] using h₁
  have hne : ∫ g, φ g * Θ g ∂μ ≠ 0 := by
    rw [← (hΘ μ).2 φ, ha.2.1]
    exact one_ne_zero
  exact ⟨φ, ha, hb, hc,
    exists_isOpen_sigmaElliptic_sigmaOrbitalIntegral_ne_zero hE μ φ Θ hint₁ hne hinv hc⟩

end Langlands.BaseChange
