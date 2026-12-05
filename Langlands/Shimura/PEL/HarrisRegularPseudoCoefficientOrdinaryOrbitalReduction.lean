import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace

/-! # Reduction of the regular ordinary orbital formula to an inverse matrix coefficient -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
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
local notation "s" => ((-1 : ℂ) ^ (n - 1))

/-- The unsigned delta pairing of a normalized inverse coefficient with regular
tempered characters on the full norm-one group. -/
def HarrisNormOneCoefficientCharacterPairing (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (P₀ : RealRepresentation.{u,v,w,h} D C) (b : G₁ → ℂ) : Prop :=
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    Integrable (fun g : G₁ => b g * Θ g) μ ∧
      (∫ g : G₁, b g * Θ g ∂μ) = if P.IsEquivalent P₀ then 1 else 0

/-- The additional coefficient is indexed by `none`. The other indices are the
restrictions of the fully centrally covariant compact tests. Regular orbital evaluation
on this family lies in the pointwise closure of the span of the character pairings. -/
def HarrisNormOneCoefficientOrbitalDensity [Module.Finite ℚ A]
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) (b : G₁ → ℂ) : Prop :=
  let I := Option {f : TestFunction σ χ // IsCentrallyCovariant D f}
  let test : I → G₁ → ℂ := fun i => i.elim b fun f g => f.val.toFun g.val
  ∀ γ : G, IsRegularSemisimple D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
    (fun i : I => orbitalIntegral (normalized σ γ) O.quotient (test i)) ∈
      closure (Submodule.span ℂ {θ : I → ℂ |
        ∃ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
          P.IsTempered μ ∧ HasCentralCharacter σ P.linearAction χ⁻¹ ∧
          P.IsRegularCharacterFunction μ χ Θ ∧
          θ = fun i => ∫ g : G₁, test i g * Θ g ∂μ} : Set _)

/-- The unsigned ordinary orbital formula of the coefficient on the norm-one group,
for the supplied centralizer and quotient measures. -/
def HarrisNormOneCoefficientOrdinaryOrbitalFormula [Module.Finite ℚ A]
    (μ : Measure G₁) (Θ : G → ℂ) (b : G₁ → ℂ) : Prop :=
  ∀ γ : G, IsRegularSemisimple D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b) O.quotient ∧
    (¬ IsElliptic D C γ →
      orbitalIntegral (normalized σ γ) O.quotient b = 0) ∧
    (IsElliptic D C γ →
      orbitalIntegral (normalized σ γ) O.quotient b =
        Θ ((normalized σ γ).val⁻¹) / ((O.centralizer Set.univ).toReal : ℂ))

/-- The required analytic data for a single normalized inverse matrix coefficient of
each discrete series. The same coefficient serves in the pairing, density and orbital
formula, and the character in the orbital formula represents the trace on compact tests. -/
def HarrisNormOneDiscreteSeriesCoefficientStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∃ (x : P₀.finitePart.toSubmodule) (d : ℝ) (Θ : G → ℂ),
      ‖(x : P₀.Space)‖ = 1 ∧ 0 < d ∧ P₀.IsRegularCharacterFunction μ χ Θ ∧
      let b : G₁ → ℂ :=
        fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
      HarrisNormOneCoefficientCharacterPairing D C μ χ P₀ b ∧
      HarrisNormOneCoefficientOrbitalDensity.{u,v,w,h} D C μ χ b ∧
      HarrisNormOneCoefficientOrdinaryOrbitalFormula D C μ Θ b

/-- The signed ordinary orbital formula follows from the analytic inputs for a
normalized inverse coefficient. -/
def HarrisRegularPseudoCoefficientOrdinaryOrbitalReductionStatement : Prop :=
  HarrisNormOneDiscreteSeriesCoefficientStatement.{u,v,w,h} D C →
    HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement.{u,v,w,h} D C

private theorem compare_coefficient_orbital [Module.Finite ℚ A]
    {μ : Measure G₁} {χ : Subgroup.center G →* ℂˣ} {P₀ : RealRepresentation.{u,v,w,h} D C}
    {b : G₁ → ℂ} (hpairing : HarrisNormOneCoefficientCharacterPairing D C μ χ P₀ b)
    (hdensity : HarrisNormOneCoefficientOrbitalDensity.{u,v,w,h} D C μ χ b)
    (f : TestFunction σ χ) (hcov : IsCentrallyCovariant D f)
    (htrace : ∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
      P.HasTrace μ f.toFun (if P.IsEquivalent P₀ then s else 0))
    (γ : G) (hγ : IsRegularSemisimple D C γ) {c : ℝ} (O : OrbitalMeasures D C μ γ c) :
    orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val) =
      s * orbitalIntegral (normalized σ γ) O.quotient b := by
  let I := Option {f : TestFunction σ χ // IsCentrallyCovariant D f}
  let i : I := some ⟨f, hcov⟩
  let ev : (I → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i - s • LinearMap.proj none
  have hclosed : IsClosed (LinearMap.ker ev : Set (I → ℂ)) :=
    isClosed_eq ((continuous_apply i).sub (continuous_const.mul (continuous_apply none)))
      continuous_const
  refine sub_eq_zero.mp (closure_minimal (Submodule.span_le.2 ?_) hclosed (hdensity γ hγ c O))
  rintro θ ⟨P, Θ, htemp, hcentral, hΘ, rfl⟩
  change (∫ g : G₁, f.toFun g * Θ g ∂μ) - s * (∫ g : G₁, b g * Θ g ∂μ) = 0
  rw [RealRepresentation.hasTrace_unique (hΘ.2.2 f).2 (htrace P hcentral htemp),
    (hpairing P Θ htemp hcentral hΘ).2]
  split_ifs <;> simp

private theorem orbitalIntegral_scale [Module.Finite ℚ A]
    {μ : Measure G₁} {γ : G} {c : ℝ} (O : OrbitalMeasures D C μ γ c)
    (a : ℂ) (b : G₁ → ℂ) :
    orbitalIntegral (normalized σ γ) O.quotient (a • b) =
      a * orbitalIntegral (normalized σ γ) O.quotient b := by
  change (∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) (a • b) q ∂O.quotient) =
    a * (∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b q ∂O.quotient)
  have hfun : twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) (a • b) =
      fun q => a • twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b q :=
    funext fun q => Quotient.inductionOn q fun _ => rfl
  rw [hfun, integral_smul]
  rfl

private theorem regularCharacter_inv_eq_scale_mul
    {μ : Measure G₁} {χ : Subgroup.center G →* ℂˣ} {P : RealRepresentation.{u,v,w,h} D C}
    {Θ : G → ℂ} (hΘ : P.IsRegularCharacterFunction μ χ Θ) (γ : G) :
    Θ γ⁻¹ = (χ (scalarCentral σ (scale σ γ)) : ℂ) * Θ ((normalized σ γ).val⁻¹) := by
  let z := scalarCentral σ (scale σ γ)
  have hz : (z : G) * (normalized σ γ).val = γ := scalarPoint_mul_normalized σ γ
  have hinv : γ⁻¹ = (z⁻¹ : Subgroup.center G).val * (normalized σ γ).val⁻¹ := by
    calc
      γ⁻¹ = ((z : G) * (normalized σ γ).val)⁻¹ := congrArg Inv.inv hz.symm
      _ = _ := by
        rw [mul_inv_rev]
        exact Subgroup.mem_center_iff.mp (z⁻¹).property _
  rw [hinv, hΘ.2.1 z⁻¹]
  have hχ : (χ⁻¹) z⁻¹ = χ z := by
    change (χ z⁻¹)⁻¹ = χ z
    rw [map_inv, inv_inv]
  rw [hχ]

theorem harrisRegularPseudoCoefficientOrdinaryOrbitalReduction :
    HarrisRegularPseudoCoefficientOrdinaryOrbitalReductionStatement.{u,v,w,h} D C := by
  intro hcoefficient
  let _ : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ P₀ hds hcentral f hcov htrace
  obtain ⟨x, d, Θ, _, _, hΘ, hpairing, hdensity, hformula⟩ :=
    hcoefficient χ μ hμ P₀ hds hcentral
  refine ⟨Θ, hΘ, fun γ hγ c O => ?_⟩
  have hcompare := compare_coefficient_orbital D C hpairing hdensity f hcov htrace γ hγ O
  rw [orbitalTest_eq_scale_smul D f γ, orbitalIntegral_scale D C O, hcompare]
  obtain ⟨_, hnonelliptic, helliptic⟩ := hformula γ hγ c O
  refine ⟨fun h => by rw [hnonelliptic h, mul_zero, mul_zero], fun h => ?_⟩
  rw [helliptic h, regularCharacter_inv_eq_scale_mul D C hΘ γ, ← mul_div_assoc, ← mul_div_assoc]
  ring

end Langlands.Shimura.KottwitzReal
