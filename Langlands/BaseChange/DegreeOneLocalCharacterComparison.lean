import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.WeightedConcordance
import Langlands.JacquetLanglands.LocalValueDensity
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Degree-one character comparison on concordant tests -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

universe uK uL uW

/-- In degree one, the trace distribution of the original representation and that of
its pullback agree on concordant regularly supported tests in characteristic zero. -/
def DegreeOneLocalCharacterComparisonStatement : Prop :=
  ∀ (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (L : Type uL) [CommRing L] [Algebra K L] [Module.Finite K L]
    [TopologicalSpace L] [IsTopologicalRing L] [IsModuleTopology K L]
    (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ 1 →
    ∀ (n : ℕ) (e : GeneralLinear n K ≃ₜ* GeneralLinear n L),
    (∀ g, e g = baseChange K L n g) →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n L) W),
    Representation.IsIrreducible τ →
    ∀ (hτ : IsAdmissible τ) (h₀ : IsAdmissible (τ.comp e.toMonoidHom)),
    haveI := LocalFieldTopology.generalLinear_t2Space K n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace K n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K n
    haveI := generalLinear_t2Space_of_finite K L n
    haveI := generalLinear_locallyCompactSpace_of_finite K L n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite K L n
    ∀ [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
      [MeasurableSpace (GeneralLinear n L)] [BorelSpace (GeneralLinear n L)]
      (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n L)) (f : SchwartzBruhat (GeneralLinear n K)),
      AreConcordant σ 1 μ (μ.map e) φ f →
      IsSigmaRegularSupported σ 1 (φ : GeneralLinear n L → ℂ) →
      IsRegularSupported (f : GeneralLinear n K → ℂ) →
      Character.distribution (μ.map e) τ hτ φ =
        Character.distribution μ (τ.comp e.toMonoidHom) h₀ f

/-- Comparison of ordinary character traces on concordant tests for a degree-one
base change isomorphism. -/
theorem degreeOneLocalCharacterComparison :
    DegreeOneLocalCharacterComparisonStatement.{uK, uL, uW} := by
  classical
  intro K _ _ _ _ _ L _ _ _ _ _ _ σ hσ n e he W _ _ τ hτirr hτ h₀
  have := LocalFieldTopology.generalLinear_t2Space K n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace K n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K n
  have := generalLinear_t2Space_of_finite K L n
  have := generalLinear_locallyCompactSpace_of_finite K L n
  have := generalLinear_totallyDisconnectedSpace_of_finite K L n
  intro mK bK mL bL μ hμ φ f hc hφ hf
  have hmK : mK = borel (GeneralLinear n K) := bK.measurable_eq
  subst mK
  let _ : MeasurableSpace (GeneralLinear n K) := borel _
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  let ρ := τ.comp e.toMonoidHom
  have hρirr : Representation.IsIrreducible ρ :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ e.toMulEquiv).2 hτirr
  have hvalues := ordinaryRegularSemisimpleCharacterValues_charZero.{uK, uW} K n ρ h₀ hρirr
  let θ (g : GeneralLinear n K) : ℂ :=
    if hg : IsRegularSemisimple g then (hvalues g hg).choose else 0
  have hθ (g : GeneralLinear n K) (hg : IsRegularSemisimple g) :
      HasCharacterValue ρ h₀ g (θ g) := by
    simpa only [θ, dite_eq_left hg] using (hvalues g hg).choose_spec
  have hθconj (g : GeneralLinear n K) (hg : IsRegularSemisimple g) (x : GeneralLinear n K) :
      θ (x⁻¹ * g * x) = θ g :=
    (hθ _ ((isRegularSemisimple_conj_iff x g).2 hg)).unique ((hθ g hg).conjugate x)
  have hσone : σ = 1 := by simpa only [pow_one] using hσ.pow_eq_one
  have hpreimage {δ : GeneralLinear n L} {γ : GeneralLinear n K}
      (h : IsNormAssociated σ 1 δ γ) :
      ∃ a : GeneralLinear n K, e.symm δ = a⁻¹ * γ * a := by
    obtain ⟨y, hy⟩ := h
    have hnorm : cyclicNorm σ 1 δ = δ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, cyclicNorm_succ, cyclicNorm_zero, pow_zero,
        entrywiseAut_one_apply, one_mul]
    rw [hnorm, ← he γ] at hy
    have hy' := congrArg e.symm hy
    simp only [map_mul, map_inv, e.symm_apply_apply] at hy'
    refine ⟨(e.symm y)⁻¹, ?_⟩
    rw [← hy']
    group
  let Θ (δ : GeneralLinear n L) : ℂ := θ (e.symm δ)
  have hc' := hc.mul_of_orbitValues Θ θ hθconj (by
    intro δ γ hδγ hγ x
    obtain ⟨a, ha⟩ := hpreimage hδγ
    have hreg := (isRegularSemisimple_conj_iff a γ).2 hγ
    change θ (e.symm (x⁻¹ * δ * entrywiseAut σ n x)) = θ γ
    rw [hσone, entrywiseAut_one_apply, map_mul, map_mul, map_inv, ha,
      hθconj _ hreg, hθconj _ hγ])
  let p := Hecke.TestFunction.pullback e.toHomeomorph φ
  have hp : IsRegularSupported (p : GeneralLinear n K → ℂ) := by
    intro g hg
    obtain ⟨γ, hδγ, hγ⟩ := hφ (e g) hg
    obtain ⟨a, ha⟩ := hpreimage hδγ
    have heq : g = a⁻¹ * γ * a := (e.symm_apply_apply g).symm.trans ha
    rw [heq]
    exact (isRegularSemisimple_conj_iff a γ).2 hγ
  have hlocal (g : GeneralLinear n K) (hg : IsRegularSemisimple g) :
      HasLocalValue μ (Character.distribution μ ρ h₀) g (θ g) := hθ g hg μ
  obtain ⟨hp_int, hp_eq⟩ := HasLocalValue.integrable_mul_and_eq_integral hlocal p hp
  obtain ⟨hf_int, hf_eq⟩ := HasLocalValue.integrable_mul_and_eq_integral hlocal f hf
  let m := e.toMeasurableEquiv
  have hφ_int : Integrable (fun δ => φ δ * Θ δ) (μ.map e) := by
    apply m.measurableEmbedding.integrable_map_iff.mpr
    refine hp_int.congr (Filter.Eventually.of_forall fun g => ?_)
    change φ (e g) * θ g = φ (e g) * θ (e.symm (e g))
    rw [e.symm_apply_apply]
  have hmap : (∫ δ, φ δ * Θ δ ∂(μ.map e)) = ∫ g, p g * θ g ∂μ := by
    rw [show μ.map e = μ.map m from rfl, integral_map_equiv]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    change φ (e g) * θ (e.symm (e g)) = φ (e g) * θ g
    rw [e.symm_apply_apply]
  have htp : Hecke.TestFunction.pullback e.symm.toHomeomorph p = φ := by
    ext δ
    change φ (e (e.symm δ)) = φ δ
    rw [e.apply_symm_apply]
  have htrace := distribution_comp_equiv e μ τ hτ h₀ p
  rw [htp] at htrace
  calc
    Character.distribution (μ.map e) τ hτ φ =
        Character.distribution μ ρ h₀ p := htrace.symm
    _ = ∫ g, p g * θ g ∂μ := hp_eq
    _ = ∫ δ, φ δ * Θ δ ∂(μ.map e) := hmap.symm
    _ = ∫ g, f g * θ g ∂μ :=
      concordantIntegrableIntegralEquality K L σ 1 n hσ μ (μ.map e) _ _ hφ_int hf_int hc'
    _ = Character.distribution μ ρ h₀ f := hf_eq.symm

end Langlands.BaseChange
