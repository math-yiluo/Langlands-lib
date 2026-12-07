import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneBumpTests
import Langlands.Shimura.PEL.HarrisRegularCharacterConjugacy

/-! # Invariance of a regular character with the central character of its representation -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set

set_option autoImplicit false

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
local notation "G₁" => normOne σ

/-- Two regular representatives of the same trace character agree on the regular locus. -/
theorem eqOn_of_regularCharacter_of_centralCharacter
    (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (hPχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    {Θ Ψ : G → ℂ} (hΘ : P.IsRegularCharacterFunction μ χ Θ)
    (hΨ : P.IsRegularCharacterFunction μ χ Ψ) :
    EqOn Θ Ψ {g | IsRegularSemisimple D C g} := by
  let _ : Module.Finite ℚ A := D.finite_rat
  have hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((P.continuous_centralCharacter D C hPχ).comp
      ((continuous_scalarPoint σ).subtype_mk _))
  intro g hg
  let z := scalarCentral σ (scale σ g)
  let p (x : G₁) := z.val * x.val
  let V := p ⁻¹' {g | IsRegularSemisimple D C g}
  let f₀ (x : G₁) := Θ (p x) - Ψ (p x)
  have hp : Continuous p := continuous_const.mul continuous_subtype_val
  have hV : IsOpen V := (isOpen_isRegularSemisimple D C).preimage hp
  have hf₀ : ContinuousOn f₀ V :=
    (hΘ.1.sub hΨ.1).comp hp.continuousOn fun _ hx => hx
  have hpoint (x : G₁) : f₀ x = (χ⁻¹ z : ℂ) * (Θ x.val - Ψ x.val) := by
    simp only [f₀, p, hΘ.2.1, hΨ.2.1, mul_sub]
  have hsep : EqOn f₀ 0 V := by
    apply harrisNormOneTestSeparation D C χ hχ μ hV hf₀
    intro f _
    have htrace := RealRepresentation.hasTrace_unique (hΘ.2.2 f).2 (hΨ.2.2 f).2
    have hfactor (x : G₁) : f.toFun x.val * f₀ x =
        (χ⁻¹ z : ℂ) * (f.toFun x.val * Θ x.val - f.toFun x.val * Ψ x.val) := by
      rw [hpoint, mul_left_comm (f.toFun x.val), mul_sub (f.toFun x.val)]
    simp_rw [hfactor]
    rw [integral_const_mul, integral_sub (hΘ.2.2 f).1 (hΨ.2.2 f).1, htrace, sub_self, mul_zero]
  have hg₁ : p (normalized σ g) = g := scalarPoint_mul_normalized σ g
  have hgn : normalized σ g ∈ V := by
    change p (normalized σ g) ∈ {g | IsRegularSemisimple D C g}
    rw [hg₁]
    exact hg
  have hzero := hsep hgn
  simpa only [f₀, hg₁, Pi.zero_apply, sub_eq_zero] using hzero

/-- A regular character whose representation has the prescribed inverse central
character is constant on real conjugacy classes in the regular semisimple locus. -/
def HarrisRegularCharacterInvarianceStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsRegularCharacterFunction μ χ Θ →
    ∀ {g g' : G}, IsRegularSemisimple D C g → IsConj g g' → Θ g = Θ g'

theorem harrisRegularCharacterInvariance : HarrisRegularCharacterInvarianceStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hPχ hΘ g g' hg hconj
  let _ : IsHaarMeasure μ := hμ
  obtain ⟨x, hx⟩ := exists_normOne_conjugator D hconj
  rw [hx]
  exact eqOn_of_regularCharacter_of_centralCharacter D C χ μ P hPχ hΘ (hΘ.conjugate x) hg

end Langlands.Shimura.KottwitzReal
