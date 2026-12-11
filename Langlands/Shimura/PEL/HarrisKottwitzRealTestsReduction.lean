import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzPacketAverage
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration

/-! # Reduction of the Harris real tests to individual functions at one Haar measure -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped BigOperators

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
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable [Module.Finite ℚ A]

/-- Real packet witnesses at one measure and the Euler–Poincaré trace identity
for their sum. -/
def HarrisKottwitzIndividualTests (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) : Prop :=
  ∃ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
      (f : Fin m → TestFunction σ χ),
      0 < m ∧
      (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) ∧
      (∀ i, IsPacketMember D C ρ μ χ (packet i)) ∧
      (∀ P : RealRepresentation.{u,v,w,h} D C,
        IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) ∧
      (∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i) ∧
        HasStableOrbitalValues D C ρ μ (f i).toFun) ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
        ∃ z : Fin m → ℂ, (∀ i, P.HasTrace μ (f i).toFun (z i)) ∧
          ∑ i, z i = eulerPoincare D C ρ P / (componentCount σ : ℂ)

variable [FiniteDimensional L W]

theorem harrisKottwitzRealTestsAtMeasure_of_individualTests {μ : Measure G₁}
    [IsHaarMeasure μ]
    {χ : Subgroup.center G →* ℂˣ} (input : HarrisKottwitzIndividualTests.{u,v,w,a,h} D C ρ μ χ) :
    HarrisKottwitzRealTestsAtMeasure.{u,v,w,a,h} D C ρ μ χ := by
  obtain ⟨m, packet, f, hm, hdistinct, hmembers, hexhaustive, hindiv, hEP⟩ := input
  refine ⟨harrisKottwitzStableClassMeasures D C μ inferInstance, m, packet, f,
    hm, hdistinct, hmembers, hexhaustive, hindiv,
    hasStableOrbitalValues_packetAverage D C ρ μ hm f (fun i => (hindiv i).2), ?_⟩
  intro P hP
  obtain ⟨z, hz, hsum⟩ := hEP P hP
  refine ⟨finiteDimensional_relativeCohomology D C ρ P, ?_⟩
  have htrace := hasTrace_packetAverage D C P μ f z hz
  have hvalue : (m : ℂ)⁻¹ * (∑ i, z i) =
      eulerPoincare D C ρ P / ((m * componentCount σ : ℕ) : ℂ) := by
    simp only [hsum, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  rwa [hvalue] at htrace

omit [Module.Finite ℚ A] in
/-- The exact Harris conclusion follows from individual tests at one measure
for its coefficient character. -/
def HarrisKottwitzRealTestsReductionStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  letI : Module.Finite ℚ A := D.finite_rat
  (IsIrreducibleCoefficient D ρ →
    ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
      ∃ μ : Measure G₁, IsHaarMeasure μ ∧
        HarrisKottwitzIndividualTests.{u,v,w,a,h} D C ρ μ χ) →
    HarrisKottwitzRealTestsStatement.{u,v,w,a,h} D C ρ

set_option maxHeartbeats 2000000 in
omit [Module.Finite ℚ A] in
theorem harrisKottwitzRealTestsReduction :
    HarrisKottwitzRealTestsReductionStatement.{u,v,w,a,h} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro h hρ
  obtain ⟨hfin, hpos⟩ := harrisKottwitzComponents D C
  obtain ⟨χ, hχ⟩ := hasCentralCharacter_coefficientRepresentation D C ρ hρ
  obtain ⟨μ₀, hμ₀, hindiv⟩ := h hρ χ hχ
  letI : IsHaarMeasure μ₀ := hμ₀
  refine ⟨hfin, hpos, χ, hχ, ?_⟩
  exact harrisKottwitzHaarScaling D C ρ χ μ₀ hμ₀
    (harrisKottwitzRealTestsAtMeasure_of_individualTests D C ρ hindiv)

end Langlands.Shimura.KottwitzReal
