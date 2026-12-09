import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction

/-! # The regular stable orbital formula for Harris pseudo-coefficients -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula
open scoped Classical Matrix TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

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

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Ordinary regular orbital values, the comparison of centralizer volumes, and the
elliptic character sum imply the regular case of Kottwitz's Lemma 3.1 for the Harris group. -/
def HarrisRegularPseudoCoefficientStableOrbitalDirectReductionStatement
    [FiniteDimensional L W] : Prop :=
  HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement.{u,v,w,h} D C →
  HarrisRegularEllipticCentralizerVolumeStatement D C →
  HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ →
  HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ

theorem harrisRegularPseudoCoefficientStableOrbitalDirectReduction [FiniteDimensional L W] :
    HarrisRegularPseudoCoefficientStableOrbitalDirectReductionStatement.{u,v,w,a,h} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hOrb hVol hSum hρ χ hχ μ hμ P₀ f hP₀ hCov hTr γ hγ M
  obtain ⟨Θ, hΘ, hValues⟩ := hOrb χ μ hμ P₀ hP₀.1 hP₀.2.1 f hCov hTr.1
  have hReg (i : Fin M.size) : IsRegularSemisimple D C (M.representatives i) :=
    hγ.of_isStablyConjugate D C (M.inStableClass i)
  have hEll (i : Fin M.size) : IsElliptic D C γ ↔ IsElliptic D C (M.representatives i) :=
    isElliptic_iff_of_isStablyConjugate D C (M.inStableClass i)
  constructor
  · intro hn
    unfold stableOrbitalIntegral
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hValues _ (hReg i) _ (M.orbital i)).1 (fun hi => hn ((hEll i).mpr hi)), mul_zero]
  · intro e
    let vol : ℂ := ((M.compactForm e).measure Set.univ).toReal
    have hs : s * s = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      stableOrbitalIntegral D C M f.toFun =
          ∑ i, s * Θ (M.representatives i)⁻¹ / vol := by
        unfold stableOrbitalIntegral
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [centralizerSign_eq_one_of_isRegularSemisimple D C (hReg i), one_mul,
          (hValues _ (hReg i) _ (M.orbital i)).2 ((hEll i).mp e), hVol μ hμ γ hγ e M i]
      _ = (s * ∑ i, Θ (M.representatives i)⁻¹) / vol := by
        rw [Finset.mul_sum, Finset.sum_div]
      _ = compactFormSign D C γ *
          LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) / vol := by
        rw [hSum hρ χ hχ μ hμ P₀ hP₀ Θ hΘ γ hγ e M,
          ← mul_assoc, hs, one_mul, compactFormSign_eq_one_of_isRegularSemisimple D C hγ,
          one_mul]

end Langlands.Shimura.KottwitzReal
