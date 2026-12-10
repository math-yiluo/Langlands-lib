import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume
import Langlands.Shimura.PEL.HarrisRegularEllipticConjugacyAverage

/-! # Cancellation of the regular elliptic real centralizer mass -/

noncomputable section

open NumberField MeasureTheory
open scoped TensorProduct
open Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type} [AddCommGroup W] [Module L W] [Module.Finite L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- In a regular elliptic real stable class, weighting each orbital integral by
its centralizer mass gives the coefficient trace when the test has the regular
pseudo-coefficient orbital values. The weighted integrals are written as
integrals of the conjugates over the ambient real slice. -/
abbrev RegularEllipticRealMassCancellationStatement : Prop :=
  ∀ (μ : Measure G₁) [μ.IsHaarMeasure] (γ : G),
    IsRegularSemisimple D C γ → IsElliptic D C γ →
    ∀ (M : StableClassMeasures D C μ γ) (f : G → ℂ),
    Continuous f → HasStableOrbitalValuesAt D C ρ μ f γ →
    (∑ i : Fin M.size, ∫ x : G₁,
      orbitalTest D (M.representatives i) f
        (x⁻¹ * normalized σ (M.representatives i) * x) ∂μ) =
      LinearMap.trace ℂ (ℂ ⊗[L] W) ((D.coefficientRepresentation ρ) γ)

omit [Module.Finite L W] in
theorem regularEllipticRealMassCancellation :
    RegularEllipticRealMassCancellationStatement D C ρ := by
  intro μ hμ γ hγ he M f hf hvalue
  let vol : ℂ := (((M.compactForm he).measure Set.univ).toReal : ℂ)
  have hvol : vol ≠ 0 := Complex.ofReal_ne_zero.mpr (M.compactForm he).volume_pos.ne'
  have hstable : stableOrbitalIntegral D C M f =
      LinearMap.trace ℂ (ℂ ⊗[L] W) ((D.coefficientRepresentation ρ) γ) / vol := by
    simpa only [compactFormSign_eq_one_of_isRegularSemisimple D C hγ, one_mul] using
      (hvalue M).2 he
  have hregular (i : Fin M.size) : IsRegularSemisimple D C (M.representatives i) :=
    hγ.of_isStablyConjugate D C (M.inStableClass i)
  have helliptic (i : Fin M.size) : IsElliptic D C (M.representatives i) :=
    (isElliptic_iff_of_isStablyConjugate D C (M.inStableClass i)).mp he
  calc
    (∑ i : Fin M.size, ∫ x : G₁, orbitalTest D (M.representatives i) f
        (x⁻¹ * normalized σ (M.representatives i) * x) ∂μ) =
        vol * stableOrbitalIntegral D C M f := by
      rw [stableOrbitalIntegral, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htest : Continuous (orbitalTest D (M.representatives i) f) :=
        hf.comp (continuous_const.mul continuous_subtype_val)
      rw [(harrisRegularEllipticConjugacyAverage D C μ hμ _ (hregular i) (helliptic i)
        M.densityScale (M.orbital i) _ htest).2,
        harrisRegularEllipticCentralizerVolume D C μ hμ γ hγ he M i,
        centralizerSign_eq_one_of_isRegularSemisimple D C (hregular i), one_mul,
        Complex.real_smul]
    _ = _ := by rw [hstable, mul_comm, div_mul_cancel₀ _ hvol]

end Langlands.Shimura.KottwitzReal
