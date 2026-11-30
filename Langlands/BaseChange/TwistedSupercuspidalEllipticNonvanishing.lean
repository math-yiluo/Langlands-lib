import Langlands.BaseChange.CuspFormSigmaOrbitalVanishing
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement
import Langlands.LocalField.FiniteExtensionModuleTopology

/-!
# Twisted traces of σ-stable supercuspidals are detected on the σ-elliptic set

This module proves `TwistedSupercuspidalEllipticNonvanishingStatement` by the theorem
`twistedSupercuspidalEllipticNonvanishing`, at all three universe parameters.

For an irreducible supercuspidal representation `τ` of `GL_n(E)`, `0 < n`, and any linear
automorphism `A` of its space, a cut-off matrix coefficient `f` of `τ` has vanishing constant
terms and `tr(τ(f) ∘ A) ≠ 0` (`exists_cuspForm_twistedDistribution_ne_zero`). When `E` is a
cyclic extension of `F` with generator `σ` and `A` intertwines `τ` with `τ^σ`, the σ-orbital
integrals of `f` vanish at every σ-regular element that is not σ-elliptic
(`cuspFormSigmaOrbitalVanishing`); at σ-singular elements they need not vanish. If the twisted
character `Θ` of `τ` (`twistedCharacterLocalIntegrability`) vanished on the σ-elliptic set, the
σ-orbital integrals of `f Θ` would vanish at every σ-regular element. The comparison of integrals
with the zero function on `GL_n(F)` (`integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero`), which
uses σ-orbital integrals only at σ-regular elements, would then give
`tr(τ(f) ∘ A) = ∫ f Θ = 0`.
So `Θ(δ) ≠ 0` at some σ-elliptic `δ`, and the indicator function of a small compact open
neighbourhood of `δ` in the open σ-elliptic set is the required test function. This is the
argument of Arthur–Clozel 1989, Chapter 1, Lemma 2.12(i), with the pseudo-coefficient replaced
by a cut-off coefficient. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration Langlands.TraceFormula

universe u v uV uW

section Cutoff

open SupercuspidalCutoff

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
  [TotallyDisconnectedSpace (GeneralLinear n K)] [MeasurableSpace (GeneralLinear n K)]
  [BorelSpace (GeneralLinear n K)] (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- For an irreducible supercuspidal representation `π` of `GL_n(K)`, `0 < n`, over a
nonarchimedean local field `K`, and any linear automorphism `A` of its space, some Schwartz–Bruhat
function with vanishing constant terms (a cut-off matrix coefficient of `π`) has
`tr(π(f) ∘ A) ≠ 0`. -/
theorem exists_cuspForm_twistedDistribution_ne_zero (hn : 0 < n)
    (π : Representation ℂ (GeneralLinear n K) V) (hπ : GeneralLinear.IsSupercuspidal π)
    (hirr : π.IsIrreducible) (A : V ≃ₗ[ℂ] V) :
    ∃ f : SchwartzBruhat (GeneralLinear n K),
      HasVanishingConstantTerms (f : GeneralLinear n K → ℂ) ∧
      twistedDistribution μ π hπ.1 A.toLinearMap f ≠ 0 := by
  let := hirr
  obtain ⟨χ, -, hχ⟩ := (admissibleSchur_centralCharacter π hπ.1 hirr).exists
  have hπχ : HasCentralCharacterRep π χ := hχ
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n K))
    π.asModule
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  obtain ⟨ℓ₀, hℓ₀, -, hℓ₀s⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hπ.1.1 ⊥ (a := s) (by
      change s ∉ (⊥ : Submodule ℂ V)
      simpa only [Submodule.mem_bot] using hs)
  let ℓ := formDual π ℓ₀ χ μ hn hπ hℓ₀ s
  have hℓ : IsSmoothVector π.dual ℓ := isSmoothVector_formDual π ℓ₀ χ μ hn hπ hℓ₀ hπχ s
  have hI := integral_cutoff_formDual_ne_zero π ℓ₀ χ μ hn hπ hℓ₀ hπχ s hℓ₀s
  obtain ⟨c, hc⟩ := exists_integratedAction_cutoff_self μ π ℓ hn hπ hirr hℓ hπχ
  have hcs : c s ≠ 0 := by
    intro h0
    have h := Hecke.integratedAction_dual μ π hπ.1.1 (cutoff π ℓ hn hπ hℓ s) s ℓ
    rw [hc, h0, zero_smul, map_zero] at h
    exact hI h.symm
  set x := A.symm s with hxdef
  have hx : x ≠ 0 := fun h => hs (by rw [← A.apply_symm_apply s, ← hxdef, h, map_zero])
  have hAx : A x = s := A.apply_symm_apply s
  refine ⟨cutoff π ℓ hn hπ hℓ x, hasVanishingConstantTerms_cutoff π ℓ hn hπ hℓ x, ?_⟩
  rw [twistedDistribution_apply]
  have hS : ((Character.finiteRankIntegratedAction μ π hπ.1 (cutoff π ℓ hn hπ hℓ x)).val.comp
      A.toLinearMap).range ≤ ℂ ∙ x := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.comp_apply, Character.finiteRankIntegratedAction_coe, hc]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  rw [FiniteRankEnd.trace_eq_subspace _ (ℂ ∙ x) hS]
  have hop : FiniteRankEnd.onSubspace ((Character.finiteRankIntegratedAction μ π hπ.1
      (cutoff π ℓ hn hπ hℓ x)).val.comp A.toLinearMap) (ℂ ∙ x) hS = c s • LinearMap.id := by
    ext ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change Hecke.integratedAction μ π hπ.1.1 (cutoff π ℓ hn hπ hℓ x) (A (t • x)) =
      c s • (t • x)
    rw [map_smul, map_smul, hAx, hc, smul_comm]
  rw [hop, map_smul, LinearMap.trace_id, finrank_span_singleton hx]
  simpa using hcs

end Cutoff

/-- **Arthur–Clozel 1989, Chapter 1, Lemma 2.12(i), for supercuspidals.** The twisted trace of
a σ-stable irreducible supercuspidal representation of `GL_n(E)`, `0 < n`, is nonzero on some
Schwartz–Bruhat function supported in the σ-elliptic set. -/
theorem twistedSupercuspidalEllipticNonvanishing :
    TwistedSupercuspidalEllipticNonvanishingStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE hn
  have : Module.Finite F E := hE.1
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro W _ _ τ hτ hirr A μ _
  -- A cusp form with nonzero twisted trace, from a cut-off matrix coefficient of `τ`.
  obtain ⟨φ₀, hcusp, htr⟩ : ∃ f : SchwartzBruhat (GeneralLinear n E),
      HasVanishingConstantTerms (f : GeneralLinear n E → ℂ) ∧
      twistedDistribution μ τ hτ.1 A.toLinearMap f ≠ 0 := by
    let := LocalField.FiniteExtension.valuativeRel F E
    have := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    exact exists_cuspForm_twistedDistribution_ne_zero μ hn τ hτ hirr A.toLinearEquiv
  -- Its σ-orbital integrals vanish at σ-regular elements that are not σ-elliptic.
  have hvan := cuspFormSigmaOrbitalVanishing F E σ l n hE hn μ φ₀ hcusp
  obtain ⟨Θ, hΘ, hloc⟩ := twistedCharacterLocalIntegrability F E σ l n hE τ hτ.1 hirr A
  have hA : ∀ g : GeneralLinear n E, A.toLinearMap ∘ₗ τ g =
      τ ((entrywiseAut σ n).toMonoidHom g) ∘ₗ A.toLinearMap :=
    fun g => A.comp_apply_eq g
  -- The character function is invariant under σ-conjugation at σ-regular elements.
  have hinv : ∀ δ : GeneralLinear n E, IsSigmaRegular σ l δ →
      ∀ x : GeneralLinear n E, Θ (x⁻¹ * δ * entrywiseAut σ n x) = Θ δ := by
    intro δ hδ x
    have hδ' : IsSigmaRegular σ l (x⁻¹ * δ * entrywiseAut σ n x) := by
      obtain ⟨γ, hδγ, hγ⟩ := hδ
      refine ⟨γ, ?_, hγ⟩
      simpa using hδγ.twistedConj hE.pow_eq_one x 1
    have h1 := (hΘ.hasTwistedCharacterValue (hloc δ hδ)).twistedConj hA x⁻¹
    have heq : x⁻¹ * δ * ((entrywiseAut σ n).toMonoidHom x⁻¹)⁻¹ =
        x⁻¹ * δ * entrywiseAut σ n x := by
      simp
    rw [heq] at h1
    exact (hΘ.hasTwistedCharacterValue (hloc _ hδ')).unique h1
  by_cases hex : ∃ δ : GeneralLinear n E, IsSigmaElliptic σ l δ ∧ Θ δ ≠ 0
  · obtain ⟨δ, hδ, hΘδ⟩ := hex
    have hδr : IsSigmaRegular σ l δ := by
      obtain ⟨γ, hδγ, hγ⟩ := hδ
      exact ⟨γ, hδγ, hγ.isRegularSemisimple⟩
    obtain ⟨φ, hφR, hφ⟩ := exists_support_subset_ne_zero_of_hasLocalValue
      ((hΘ.hasTwistedCharacterValue (hloc δ hδr)) μ) hΘδ
      (isOpen_setOf_isSigmaElliptic hE n) hδ
    exact ⟨φ, fun x hx => hφR hx, hφ⟩
  · push Not at hex
    exfalso
    apply htr
    have hint₁ : Integrable (fun g => φ₀ g * Θ g) μ := by
      have h₁ := ((hΘ μ).1).integrable_smul_left_of_hasCompactSupport φ₀.continuous
        φ₀.hasCompactSupport
      simpa only [smul_eq_mul] using h₁
    rw [(hΘ μ).2 φ₀]
    refine integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero hE μ hint₁ ?_
    intro δ hδ μδ _ _ νδ hc
    have hfun : twistedOrbitFunction (entrywiseAut σ n) δ (fun g => φ₀ g * Θ g) =
        fun q => Θ δ * twistedOrbitFunction (entrywiseAut σ n) δ (⇑φ₀) q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        simp only [twistedOrbitFunction_mk]
        rw [hinv δ hδ x, mul_comm]
    rw [sigmaOrbitalIntegral, twistedOrbitalIntegral, hfun, integral_const_mul]
    by_cases hell : IsSigmaElliptic σ l δ
    · rw [hex δ hell, zero_mul]
    · have h₀ := hvan δ hδ hell μδ νδ hc
      rw [sigmaOrbitalIntegral, twistedOrbitalIntegral] at h₀
      rw [h₀, mul_zero]

end Langlands.BaseChange
