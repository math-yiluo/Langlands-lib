import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCharacterPairing
import Langlands.Shimura.PEL.HarrisNormOneEllipticCharacter
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientOrdinaryOrbitalReduction

/-! # The analytic inputs for a normalized discrete-series inverse coefficient -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.TraceFormula
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {D C} in
/-- A unit `K_∞`-finite vector whose diagonal inverse coefficient is smooth on the norm-one
group, with a positive constant `d` for which `d` times the `L²` pairing of the inverse
coefficients of any two vectors is their inner product. For a discrete series, `d` is the
formal degree for the Haar measure `μ`. -/
def RealRepresentation.IsNormalizedInverseCoefficient (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) (x : P.finitePart.toSubmodule) (d : ℝ) : Prop :=
  ‖(x : P.Space)‖ = 1 ∧ 0 < d ∧
  IsSmoothOnNormOne σ (fun g => ⟪(x : P.Space), P.action g.val⁻¹ (x : P.Space)⟫_ℂ) ∧
  let a := fun (y : P.Space) (g : G₁) => ⟪(x : P.Space), P.action g.val⁻¹ y⟫_ℂ
  ∀ y z : P.Space, Integrable (fun g => ⟪a y g, a z g⟫_ℂ) μ ∧
    (d : ℂ) * (∫ g, ⟪a y g, a z g⟫_ℂ ∂μ) = ⟪y, z⟫_ℂ

/-- Every discrete series with a central character has a regular character function:
a representative of its trace character on compact tests that is continuous on the regular
semisimple locus and centrally covariant. This is Harish-Chandra's regularity theorem. -/
def HarrisNormOneDiscreteSeriesRegularCharacterStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∃ Θ : G → ℂ, P.IsRegularCharacterFunction μ χ Θ

/-- The normalized inverse coefficient of a discrete series is absolutely integrable
against every regular tempered character of the same central character. -/
def HarrisNormOneCoefficientTemperedIntegrabilityStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    Integrable (fun g : G₁ => b g * Θ g.val) μ

/-- The absolutely convergent pairing of the normalized inverse coefficient of a discrete
series with a regular character of a tempered representation of the same central character
outside the discrete series vanishes. -/
def HarrisNormOneCoefficientNonDiscreteVanishingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → ¬ P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    Integrable (fun g : G₁ => b g * Θ g.val) μ →
    (∫ g : G₁, b g * Θ g.val ∂μ) = 0

/-- At every regular semisimple non-elliptic point the ordinary orbital integral of the
normalized inverse coefficient of a discrete series converges absolutely and vanishes, for
all supplied centralizer and quotient measures. -/
def HarrisNormOneCoefficientNonEllipticVanishingStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  ∀ γ : G, IsRegularSemisimple D C γ → ¬ IsElliptic D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b) O.quotient ∧
      orbitalIntegral (normalized σ γ) O.quotient b = 0

/-- On the regular elliptic part `V` of the norm-one group, the conjugacy integrals
`y ↦ ∫ b(x⁻¹ y⁻¹ x) dx` of the normalized inverse coefficient of a discrete series converge
absolutely, the integrals `∫ |b(x⁻¹ y⁻¹ x)| dx` of the absolute values are bounded on compact
subsets of `V`, and the complex-valued conjugacy integrals are continuous on `V`. -/
def HarrisNormOneCoefficientEllipticConvergenceStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
    let V : Set G₁ := {y | IsRegularSemisimple D C y.val ∧ IsElliptic D C y.val}
    let k := fun (x y : G₁) => b (x⁻¹ * y⁻¹ * x)
    (∀ y ∈ V, Integrable (fun x => k x y) μ) ∧
      (∀ K ⊆ V, IsCompact K → ∃ M : ℝ, ∀ y ∈ K, (∫ x, ‖k x y‖ ∂μ) ≤ M) ∧
      ContinuousOn (fun y => ∫ x, k x y ∂μ) V

/-- Regular orbital evaluation on the family of the normalized inverse coefficient of a
discrete series and the centrally covariant compact tests lies in the pointwise closure of
the span of the regular tempered character pairings. -/
def HarrisNormOneCoefficientDensityStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    HarrisNormOneCoefficientOrbitalDensity.{u,v,w,h} D C μ χ
      (fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ)

/-- The six analytic inputs give a normalized inverse coefficient with all the data of
`HarrisNormOneDiscreteSeriesCoefficientStatement`. -/
def HarrisNormOneDiscreteSeriesCoefficientReductionStatement : Prop :=
  HarrisNormOneDiscreteSeriesRegularCharacterStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientTemperedIntegrabilityStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientNonDiscreteVanishingStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientNonEllipticVanishingStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientEllipticConvergenceStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientDensityStatement.{u,v,w,h} D C →
    HarrisNormOneDiscreteSeriesCoefficientStatement.{u,v,w,h} D C

private theorem isEquivalent_refl (P : RealRepresentation.{u,v,w,h} D C) : P.IsEquivalent P :=
  ⟨ContinuousLinearEquiv.refl ℂ P.Space, fun _ _ => rfl⟩

theorem harrisNormOneDiscreteSeriesCoefficientReduction :
    HarrisNormOneDiscreteSeriesCoefficientReductionStatement.{u,v,w,h} D C := by
  intro hreg htemp hnondisc hnonell hell hdens
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ P₀ hP₀ hχ₀
  let : IsHaarMeasure μ := hμ
  obtain ⟨x, hx, hsmooth⟩ := harrisNormOneSmoothFiniteVector D C μ P₀ χ⁻¹ hP₀.1 hχ₀
  obtain ⟨d, hd, _, hpair⟩ :=
    harrisNormOneUnitVectorCoefficientNormalization D C χ μ hμ P₀ hP₀ hχ₀ x hx
  have hnorm : P₀.IsNormalizedInverseCoefficient μ x d :=
    ⟨hx, hd, hsmooth (x : P₀.Space), hpair⟩
  obtain ⟨Θ₀, hΘ₀⟩ := hreg χ μ hμ P₀ hP₀ hχ₀
  refine ⟨x, d, Θ₀, hx, hd, hΘ₀, ?_, hdens χ μ hμ P₀ x d hP₀ hχ₀ hnorm, ?_⟩
  · intro P Θ hP hχ hΘ
    have hint := htemp χ μ hμ P₀ x d hP₀ hχ₀ hnorm P Θ hP hχ hΘ
    refine ⟨hint, ?_⟩
    have hds := harrisNormOneDiscreteSeriesCharacterPairing D C χ μ P₀ x d hP₀ hχ₀ hx
      (hsmooth (x : P₀.Space)) (fun y z => (hpair y z).2)
    by_cases hPds : P.IsDiscreteSeries μ
    · exact hds P Θ hPds hχ hΘ hint
    · by_cases hequiv : P.IsEquivalent P₀
      · have hΘ' : P₀.IsRegularCharacterFunction μ χ Θ :=
          ⟨hΘ.1, hΘ.2.1, fun f => ⟨(hΘ.2.2 f).1,
            (hequiv.hasTrace_iff μ f.toFun _).mp (hΘ.2.2 f).2⟩⟩
        rw [ite_eq_left hequiv]
        have h1 := hds P₀ Θ hP₀ hχ₀ hΘ' hint
        rwa [ite_eq_left (isEquivalent_refl D C P₀)] at h1
      · rw [ite_eq_right hequiv]
        exact hnondisc χ μ hμ P₀ x d hP₀ hχ₀ hnorm P Θ hP hPds hχ hΘ hint
  · intro γ hγ c O
    obtain ⟨hint, hbound, hcont⟩ := hell χ μ hμ P₀ x d hP₀ hχ₀ hnorm
    have helliptic (he : IsElliptic D C γ) :=
      harrisNormOneEllipticCharacterComparison D C χ μ hμ P₀ (x : P₀.Space) d Θ₀ hP₀.1 hd
        hχ₀ hΘ₀ hpair hint hbound hcont γ hγ he c O
    by_cases he : IsElliptic D C γ
    · exact ⟨(helliptic he).1, fun h => absurd he h, fun _ => (helliptic he).2⟩
    · obtain ⟨hi, hz⟩ := hnonell χ μ hμ P₀ x d hP₀ hχ₀ hnorm γ hγ he c O
      exact ⟨hi, fun _ => hz, fun h => absurd h he⟩

/-- The six analytic inputs give the signed ordinary regular orbital formula for
discrete-series pseudo-coefficients. -/
def HarrisRegularPseudoCoefficientOrdinaryOrbitalFromInputsStatement : Prop :=
  HarrisNormOneDiscreteSeriesRegularCharacterStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientTemperedIntegrabilityStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientNonDiscreteVanishingStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientNonEllipticVanishingStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientEllipticConvergenceStatement.{u,v,w,h} D C →
  HarrisNormOneCoefficientDensityStatement.{u,v,w,h} D C →
    HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement.{u,v,w,h} D C

theorem harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs :
    HarrisRegularPseudoCoefficientOrdinaryOrbitalFromInputsStatement.{u,v,w,h} D C :=
  fun h₁ h₂ h₃ h₄ h₅ h₆ => harrisRegularPseudoCoefficientOrdinaryOrbitalReduction D C
    (harrisNormOneDiscreteSeriesCoefficientReduction D C h₁ h₂ h₃ h₄ h₅ h₆)

end Langlands.Shimura.KottwitzReal
