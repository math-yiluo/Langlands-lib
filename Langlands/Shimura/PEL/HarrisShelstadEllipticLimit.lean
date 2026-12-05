import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

/-! # Shelstad's limit formula at elliptic semisimple points of the Harris group

The proposition `HarrisShelstadEllipticLimitStatement` is Shelstad's Lemma 2.9.3 for
the Harris similitude group, in the vocabulary of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`. The module states it and does not
prove it. -/

noncomputable section

open Algebra NumberField Filter MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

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

/-- Shelstad's limit formula (her Lemma 2.9.3) for the Harris group: for a test function
whose stable orbital integrals vanish at the regular non-elliptic points, and for regular
elliptic points `γ k` with the multiplier of an elliptic semisimple point `γ₀` and tending
to `γ₀`, the stable orbital integrals at `γ k`, multiplied by the volumes of the compact
inner forms of their centralizers modulo the positive real scalars, tend to the stable
orbital integral at `γ₀` multiplied by the corresponding volume for `γ₀` and by Kottwitz's
sign `compactFormSign D C γ₀`. -/
def HarrisShelstadEllipticLimitStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, HasRegularNonEllipticVanishing D C μ f.toFun →
  ∀ γ₀ : G, IsSemisimple D C γ₀ →
  ∀ (e₀ : IsElliptic D C γ₀) (M₀ : StableClassMeasures D C μ γ₀) (γ : ℕ → G),
    (∀ k, IsRegularSemisimple D C (γ k)) →
  ∀ (hell : ∀ k, IsElliptic D C (γ k)) (M : ∀ k, StableClassMeasures D C μ (γ k)),
    (∀ k, multiplier σ (γ k) = multiplier σ γ₀) → Tendsto γ atTop (𝓝 γ₀) →
    Tendsto (fun k => ((((M k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (M k) f.toFun) atTop
      (𝓝 (compactFormSign D C γ₀ * (((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C M₀ f.toFun))

end Langlands.Shimura.KottwitzReal
