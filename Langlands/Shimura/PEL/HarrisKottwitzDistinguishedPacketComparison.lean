import Langlands.Shimura.PEL.HarrisKottwitzCoefficientEligibleType
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacketBijection

/-!
# The Harris packet and the packet of the distinguished factor

For an irreducible coefficient representation with central character `χ` and a Haar measure on
the norm-one slice, the equivalence classes of the Harris packet (`HarrisPacketClasses`) are in
bijection with the equivalence classes of the packet of the one-place signature unitary group
`HarrisUnitaryGroup n Unit ()` (the matrix model of `U(n-1,1)`) at the central character and Lie
action restricted from the distinguished factor, for every Haar measure on that group.
-/

noncomputable section

open NumberField Algebra MeasureTheory
open Langlands.Archimedean
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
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
local notation "G₁" => ↥(normOne σ)
local notation "coeff" => (coefficientDualLie D ρ).comp (normOneLieInclusion D C)
local notation "χₘ" => harrisNormOneMatrixCentralCharacter D C

/-- **The Harris packet and the distinguished packet.** For an irreducible coefficient
representation with central character `χ`, a Haar measure `μ` on the norm-one slice and a Haar
measure `μ₁` on `HarrisUnitaryGroup n Unit ()`, the classes of the Harris packet are in bijection
with the classes of the one-place matrix packet at the central character
`χₘ(χ⁻¹) ∘ harrisMatrixDistinguishedCenterInclusion` and the Lie action
`coeff ∘ harrisFactorLieInclusion`, where `coeff` is the dual coefficient action restricted to
the norm-one Lie algebra. -/
def HarrisDistinguishedPacketComparisonStatement : Prop :=
  ∀ (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁), μ.IsHaarMeasure →
  ∀ (μ₁ : Measure ↥(HarrisUnitaryGroup n Unit ())), μ₁.IsHaarMeasure →
  ∀ (χ : Subgroup.center G →* ℂˣ),
    IsIrreducibleCoefficient D ρ → HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    Nonempty (HarrisPacketClasses.{u,v,w,a,h} D C ρ μ χ ≃
      HarrisMatrixPacketClasses.{0,a,h} n Unit () μ₁
        ((χₘ hr χ⁻¹).comp (harrisMatrixDistinguishedCenterInclusion n d))
        ((coeff).comp (harrisFactorLieInclusion n d)))

theorem harrisDistinguishedPacketComparison :
    HarrisDistinguishedPacketComparisonStatement.{u,v,w,a,h} D C ρ := by
  intro hr μ hμ μ₁ hμ₁ χ hirr hχ
  let : Module.Finite ℚ A := D.finite_rat
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hirr
  have : Nontrivial (Module.Dual ℂ (ℂ ⊗[L] W)) :=
    nontrivial_coefficientDual_of_isIrreducibleCoefficient D ρ hirr
  have : CompactSpace (harrisMatrixCompactComplement n d) :=
    compactSpace_harrisMatrixCompactComplement n d
  obtain ⟨e₁⟩ := harrisNormOnePacketComparison.{u,v,w,a,h} D C ρ hr μ χ hirr hχ
  obtain ⟨e₂⟩ := harrisNormOneMatrixPacketComparison.{u,v,w,a,h} D C ρ hr μ χ
  obtain ⟨m, τ, dτ, hel⟩ := harrisCoefficientEligibleType D C ρ hr χ hirr hχ
  have hω := harrisNormOneMatrixMeasure_isHaar D C hr μ
  obtain ⟨e₃⟩ := harrisMatrixPacketDistinguishedBijection_statement.{u,a,h} n d
    (harrisNormOneMatrixMeasure D C hr μ) μ₁ Measure.haar (χₘ hr χ⁻¹) coeff hω hμ₁
    inferInstance m τ dτ hel
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Langlands.Shimura.KottwitzReal
