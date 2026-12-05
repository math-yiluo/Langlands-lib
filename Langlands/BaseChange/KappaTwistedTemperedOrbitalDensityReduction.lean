import Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReductionStatement
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-!
# The tempered density of `κ`-twisted traces from four statements: proof

Proof of `KappaTwistedTemperedOrbitalDensityReductionStatement`. The auxiliary results are the
behaviour of weighted orbital integrals, and of `kappaOrbitalIntegral`, under conjugation of
the base point. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Moving the base point of a weighted orbital integral from `δ` to `x⁻¹ δ x`, and the
quotient measure along left translation by `x⁻¹`, multiplies the integral by `ω(x)⁻¹`. -/
theorem weightedOrbitalIntegral_twistedQuotientConj (ω : G →* Circle) (x δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (twistedConj (MonoidHom.id G) x δ),
      ω c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ) :
    weightedOrbitalIntegral ω (twistedConj (MonoidHom.id G) x δ) hω'
        (Measure.map (twistedQuotientConj (MonoidHom.id G) x δ) ν) f =
      ((ω x⁻¹ : Circle) : ℂ) * weightedOrbitalIntegral ω δ hω ν f := by
  unfold weightedOrbitalIntegral
  let e := (twistedQuotientConj (MonoidHom.id G) x δ).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction ω _ hω' f q ∂Measure.map e ν) = _
  rw [integral_map_equiv e, ← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    change weightedOrbitFunction ω _ hω' f
        (twistedQuotientConj (MonoidHom.id G) x δ (Quotient.mk _ g)) = _
    rw [twistedQuotientConj_mk, weightedOrbitFunction_mk, weightedOrbitFunction_mk]
    have harg : (x⁻¹ * g)⁻¹ * twistedConj (MonoidHom.id G) x δ * (x⁻¹ * g) =
        g⁻¹ * δ * g := by
      simp only [twistedConj_apply, MonoidHom.id_apply]
      group
    rw [harg, map_mul, Circle.coe_mul, mul_assoc]

end Conjugation

section KappaConjugation

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}

omit [TopologicalSpace F] [IsTopologicalRing F] in
/-- `κ ∘ det` is trivial on the centralizer of `x⁻¹ γ x` exactly when it is trivial on the
centralizer of `γ`. -/
theorem kappa_trivial_conj_iff (κ : Fˣ →* Circle) (x γ : GeneralLinear n F) :
    (∀ c ∈ glCentralizer (twistedConj (MonoidHom.id _) x γ),
        (κ.comp GeneralLinear.determinant) c = 1) ↔
      ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1 := by
  have hdet : ∀ c : GeneralLinear n F,
      (κ.comp GeneralLinear.determinant) (x⁻¹ * c * x) =
        (κ.comp GeneralLinear.determinant) c := by
    intro c
    simp only [map_mul, map_inv]
    rw [mul_comm (_ : Circle)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro h c hc
    rw [← hdet c]
    exact h _ ((conj_mem_twistedCentralizer_iff (MonoidHom.id _) x γ c).2 hc)
  · intro h c hc
    have hc' : x * c * x⁻¹ ∈ glCentralizer γ := by
      apply (conj_mem_twistedCentralizer_iff (MonoidHom.id _) x γ _).1
      rw [show x⁻¹ * (x * c * x⁻¹) * x = c by group]
      exact hc
    rw [← h _ hc', ← hdet (x * c * x⁻¹), show x⁻¹ * (x * c * x⁻¹) * x = c by group]

/-- Conjugation covariance of `kappaOrbitalIntegral`: moving the base point from `γ` to
`x⁻¹ γ x` and the quotient measure along left translation by `x⁻¹` multiplies the
`κ`-orbital integral by `κ(det x)⁻¹`. -/
theorem kappaOrbitalIntegral_twistedQuotientConj (κ : Fˣ →* Circle) (x γ : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (φ : GeneralLinear n F → ℂ) :
    kappaOrbitalIntegral κ (twistedConj (MonoidHom.id _) x γ)
        (Measure.map (twistedQuotientConj (MonoidHom.id _) x γ) ν) φ =
      (((κ.comp GeneralLinear.determinant) x⁻¹ : Circle) : ℂ) *
        kappaOrbitalIntegral κ γ ν φ := by
  unfold kappaOrbitalIntegral
  by_cases h : ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1
  · have h' := (kappa_trivial_conj_iff κ x γ).2 h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    exact weightedOrbitalIntegral_twistedQuotientConj _ x γ h h' ν φ
  · have h' : ¬ ∀ c ∈ glCentralizer (twistedConj (MonoidHom.id _) x γ),
        (κ.comp GeneralLinear.determinant) c = 1 :=
      fun h' => h ((kappa_trivial_conj_iff κ x γ).1 h')
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'), mul_zero]

end KappaConjugation

universe u v uW uV

/-- `κ ^ [E : F] = 1` for a character `κ` of `F^×` trivial on `N_{E/F}(E^×)`: `x ^ [E : F]` is
the norm of `x ∈ F^×`. -/
theorem kappa_pow_finrank_eq_one {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
    [FiniteDimensional F E] (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) :
    κ ^ Module.finrank F E = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, ← MonoidHom.mem_ker, hκ]
  refine ⟨Units.map (algebraMap F E).toMonoidHom x, ?_⟩
  ext
  simp [LocalClassField.normUnits, Algebra.norm_algebraMap]

/-- **Waldspurger 1991, Lemme III.1, from four statements.** -/
theorem kappaTwistedTemperedOrbitalDensity_of_inputs :
    KappaTwistedTemperedOrbitalDensityReductionStatement.{u, v, uW, uV} := by
  intro hS1 hS3 hV0 hG F _ _ _ _ _ E _ _ _ _ _ _ _ σ d n hcyc hn κ hκc hκker μ _ φ htemp
    γ hγ μγ _ _ νγ hcompat
  by_contra hne
  have htriv : ∀ c ∈ glCentralizer γ, κ (GeneralLinear.determinant c) = 1 := by
    by_contra h
    apply hne
    unfold kappaOrbitalIntegral
    rw [dite_eq_right_of_eq_false (eq_false (by simpa using h))]
  obtain ⟨hdvd, hconj⟩ := hS3 F E σ d hcyc κ hκker
  obtain ⟨m, rfl⟩ : ∃ m, n = m * d := ⟨n / d, (Nat.div_mul_cancel (hdvd n γ hγ htriv)).symm⟩
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  have hd : 0 < d := by
    rw [← hcyc.2.1]
    exact Module.finrank_pos
  have hm : 0 < m := Nat.pos_of_mul_pos_right hn
  have hκd : κ ^ d = 1 := by
    rw [← hcyc.2.1]
    exact kappa_pow_finrank_eq_one κ hκker
  have hirr := hS1 F (m * d) d hn hd κ hκc hκd μ φ htemp
  let b : Module.Basis (Fin d) F E := Module.finBasisOfFinrankEq F E hcyc.2.1
  obtain ⟨g, h₀, hgh⟩ := hconj m b γ hγ htriv
  -- The argument at a point `δ` of the image of `GL_m(E)` with nonzero `κ`-orbital integral.
  have key : ∀ (δ : GeneralLinear (m * d) F) (μ₀ : Measure (glCentralizer δ))
      [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant]
      (ν₀ : Measure (LeftQuotient (glCentralizer δ))),
      IsCompatible (glCentralizer δ) μ μ₀ ν₀ →
      kappaOrbitalIntegral κ δ ν₀ (φ : GeneralLinear (m * d) F → ℂ) ≠ 0 →
      IsRegularSemisimple δ → δ = restrictionEmbedding b m h₀ → False := by
    intro δ μ₀ _ _ ν₀ hc₀ hO₀ hδrs hδ
    subst hδ
    obtain ⟨U, hUo, hU₀, hU⟩ := hV0 F E d m b κ hκc hκker φ h₀ hδrs μ μ₀ ν₀ hc₀ hO₀
    exact hG F E σ d m hcyc hm b κ hκc hκker μ φ hirr U hUo ⟨h₀, hU₀⟩
      (fun h hh => (hU h hh).1) (fun h hh => (hU h hh).2)
  have : (Measure.map (twistedCentralizerConj (MonoidHom.id _) g γ) μγ).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map _ _
  refine key (twistedConj (MonoidHom.id _) g γ)
    (Measure.map (twistedCentralizerConj (MonoidHom.id _) g γ) μγ)
    (Measure.map (twistedQuotientConj (MonoidHom.id _) g γ) νγ)
    (isCompatible_twistedQuotientConj (MonoidHom.id _) g γ μγ μ νγ hcompat) ?_ ?_ hgh
  · rw [kappaOrbitalIntegral_twistedQuotientConj]
    exact mul_ne_zero (by simp) hne
  · exact (isRegularSemisimple_conj_iff g γ).2 hγ

end Langlands.BaseChange
