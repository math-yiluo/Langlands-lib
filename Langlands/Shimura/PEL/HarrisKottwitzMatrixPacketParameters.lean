import Langlands.Shimura.PEL.HarrisIrreducibleCoefficientFinite
import Langlands.Shimura.PEL.HarrisKottwitzDualInfinitesimalParameters
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests

/-! # Integral coefficient parameters of the Harris matrix packet -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => ℂ ⊗[L] W
local notation "ξ" => (coefficientDualLie D ρ).comp (normOneLieInclusion D C)
local notation "η" => harrisNormOneMatrixCentralCharacter D C

/-- A single integral dominant weight of the dual coefficient supplies the
infinitesimal character at each reversed matrix place and the exponent of the
chosen central character on each coordinate circle. -/
def HarrisMatrixPacketParametersStatement (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ) : Prop :=
  IsIrreducibleCoefficient D ρ →
  HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∃ wt : I → Fin n → ℤ,
    (∀ i : I, Antitone (wt i)) ∧ (∀ i : I, StrictAnti (harrisShiftedWeight wt i)) ∧
    (∀ (i : I) (t : Circle) (z : Subgroup.center U),
      (∀ j : I, (z.val.val : I → M) j = if j = i then (t : ℂ) • 1 else 1) →
      η hr χ⁻¹ z = Circle.toUnits t ^ (∑ p, wt i p)) ∧
    ∀ (μ : Measure U) (R : HarrisMatrixRealRepresentation.{u,h} n I d),
      IsHarrisMatrixPacketMember n I d μ (η hr χ⁻¹) (ξ) R →
      ∀ (i : I) (z : VermaGL.center n),
        UniversalEnvelopingAlgebra.lift ℂ (R.lie.comp (harrisMatrixPlaceLie n I i)) z =
          VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z • 1

theorem harrisMatrixPacketParameters (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ) :
    HarrisMatrixPacketParametersStatement.{u,v,w,a,h} D C ρ hr χ := by
  intro hρ hχ
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hρ
  obtain ⟨f, wt, hf, hmono, hshift⟩ :=
    exists_harrisCoefficientDualIntegralHighestWeight D C ρ hρ
  refine ⟨wt, hmono, hshift, ?_, ?_⟩
  · intro i t z hz
    obtain ⟨z₀, hν, hM, hchar⟩ := harrisNormOneMatrixCenterEquiv_spec D C hr z
    rw [hchar]
    exact inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight D C ρ
      χ hχ f wt hf z₀ hν i t (by rwa [hM])
  · intro μ R hR i z
    obtain ⟨c, hc, hcR⟩ := hasCommonInfinitesimalCharacter_harrisMatrixPlace n I hR.2.2 i z
    have hfchar :
        UniversalEnvelopingAlgebra.lift ℂ ((ξ).comp (harrisMatrixPlaceLie n I i)) z f =
          VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z • f :=
      harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply D C ρ f wt hf i z
    rw [hc] at hfchar
    have hscalar : c = VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z :=
      smul_left_injective ℂ hf.1 (by simpa using hfchar)
    rwa [← hscalar]

end Langlands.Shimura.KottwitzReal
