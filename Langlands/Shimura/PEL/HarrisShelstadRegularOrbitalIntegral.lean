import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisShelstadRegularCentralizers
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume

/-! # Ambient integrals for regular elliptic Harris orbital integrals -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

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

variable [Module.Finite ℚ A]

/-- The Weil integral formula applied to a compactly supported orbit pullback. -/
theorem centralizerMass_mul_orbitalIntegral_eq_integral
    {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) {μ : Measure G₁} {c : ℝ} (γ : G)
    (O : OrbitalMeasures D C μ γ c)
    (hcompact : HasCompactSupport (fun g : G₁ => f.toFun (g.val⁻¹ * γ * g.val))) :
    ((O.centralizer Set.univ).toReal : ℂ) *
        orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun) =
      ∫ g : G₁, f.toFun (g.val⁻¹ * γ * g.val) ∂μ := by
  let : IsMulRightInvariant O.centralizer := O.rightInvariant
  let φ : G₁ → ℂ := fun g => f.toFun (g.val⁻¹ * γ * g.val)
  let m : ℂ := (O.centralizer Set.univ).toReal
  have hφ (g : G₁) : φ g =
      orbitalTest D γ f.toFun (g⁻¹ * normalized σ γ * g) := by
    change f.toFun (g.val⁻¹ * γ * g.val) =
      f.toFun (scalarPoint σ (scale σ γ) * (g.val⁻¹ * (normalized σ γ).val * g.val))
    have hs : Commute g.val⁻¹ (scalarPoint σ (scale σ γ)) :=
      Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ γ)).property _
    apply congrArg f.toFun
    calc
      g.val⁻¹ * γ * g.val =
          g.val⁻¹ * (scalarPoint σ (scale σ γ) * (normalized σ γ).val) * g.val :=
        congrArg (fun x => g.val⁻¹ * x * g.val) (scalarPoint_mul_normalized σ γ).symm
      _ = _ := by
        rw [← mul_assoc g.val⁻¹, hs.eq]
        simp only [mul_assoc]
  have hcontinuous : Continuous φ :=
    (continuous_of_isSmoothReal σ f.smooth).comp
      ((continuous_subtype_val.inv.mul continuous_const).mul continuous_subtype_val)
  have hconst (g : G₁) (h : sliceCentralizer D γ) : φ (h.val * g) = φ g := by
    rw [hφ, hφ]
    exact congrArg (orbitalTest D γ f.toFun)
      (twistedConj_left_mul (MonoidHom.id G₁) (normalized σ γ) h g)
  have haverage : quotientAverage (sliceCentralizer D γ) O.centralizer φ =
      fun q => m * twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
        (orbitalTest D γ f.toFun) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, twistedOrbitFunction_mk]
      simp_rw [hconst g]
      rw [integral_const, hφ]
      simp [m, measureReal_def, Algebra.smul_def]
  change m * (∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
    (orbitalTest D γ f.toFun) q ∂O.quotient) = ∫ g, φ g ∂μ
  rw [← O.compatible.integral_formula φ hcontinuous hcompact, haverage]
  exact (integral_const_mul m _).symm

/-- The compact centralizer mass times the regular elliptic stable orbital
integral is a signed sum of ambient integrals when the orbit pullbacks have
compact support. -/
def HarrisRegularEllipticAmbientIntegralStatement : Prop :=
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (γ : G), IsRegularSemisimple D C γ → ∀ e : IsElliptic D C γ,
  ∀ (S : StableClassMeasures D C μ γ) (χ : Subgroup.center G →* ℂˣ)
    (f : TestFunction σ χ),
    (∀ i, HasCompactSupport (fun g : G₁ =>
      f.toFun (g.val⁻¹ * S.representatives i * g.val))) →
    (((S.compactForm e).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C S f.toFun =
      ∑ i, centralizerSign D C (S.representatives i) *
        (∫ g : G₁, f.toFun (g.val⁻¹ * S.representatives i * g.val) ∂μ)

theorem harrisRegularEllipticAmbientIntegral :
    HarrisRegularEllipticAmbientIntegralStatement D C := by
  intro μ hμ γ hγ e S χ f hcompact
  classical
  rw [stableOrbitalIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← harrisRegularEllipticCentralizerVolume D C μ hμ γ hγ e S i]
  exact centralizerMass_mul_orbitalIntegral_eq_integral D C f (S.representatives i)
    (S.orbital i) (hcompact i)

end Langlands.Shimura.KottwitzReal
