import Langlands.Shimura.PEL.HarrisKottwitzRegularRealTests
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling

/-! # The real input to the regular Lefschetz trace comparison -/

open NumberField Algebra MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The central character, Haar measure and averaged test used in the regular-support
Lefschetz trace identity. The trace of the average is the Euler–Poincaré characteristic
divided by the positive denominator `N`. -/
def HasRegularLefschetzRealInput : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∃ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) (m : ℕ)
    (f : Fin m → TestFunction σ χ) (N : ℕ),
    IsHaarMeasure μ ∧ HasCentralCharacter σ (D.coefficientRepresentation ρ) χ ∧
      0 < m ∧ 0 < N ∧ HasRegularStableOrbitalValues D C ρ μ (packetAverage D f) ∧
      ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.HasTrace μ (packetAverage D f) (eulerPoincare D C ρ P / (N : ℂ))

omit [FiniteDimensional K W] in
/-- The regular packet tests provide the averaged test with the packet denominator. -/
theorem regularLefschetzRealInput_of_regularTests
    (h : HarrisKottwitzRegularRealTestsStatement.{0, 0, 0, 0, 0} D C ρ)
    (hirr : IsIrreducibleCoefficient D ρ) :
    HasRegularLefschetzRealInput D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let μ : Measure G₁ := Measure.haar
  have hμ : IsHaarMeasure μ := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨-, hcount, χ, hχ, htests⟩ := h hirr
  obtain ⟨m, _, f, hm, -, -, -, -, hvalues, htrace⟩ := (htests μ hμ).2
  refine ⟨χ, μ, m, f, m * componentCount σ, hμ, hχ, hm, Nat.mul_pos hm hcount, hvalues, ?_⟩
  exact fun P hP => (htrace P hP).2

omit [FiniteDimensional K W] in
/-- The second index test gives the average of a one-element family with denominator `n`. -/
theorem regularLefschetzRealInput_of_indexTests
    (h : HarrisKottwitzIndexRealTestsStatement.{0, 0, 0, 0, 0} D C ρ)
    (hirr : IsIrreducibleCoefficient D ρ) (hn : 0 < n)
    (hsig : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    HasRegularLefschetzRealInput D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let μ : Measure G₁ := Measure.haar
  have hμ : IsHaarMeasure μ := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨χ, hχ, htests⟩ := h hirr hsig
  obtain ⟨_, f₂, -, hvalues, htrace⟩ := (htests μ hμ).2
  have havg : packetAverage D (fun _ : Fin 1 => f₂) = f₂.toFun := by
    funext g
    simp [packetAverage]
  refine ⟨χ, μ, 1, fun _ => f₂, n, hμ, hχ, Nat.one_pos, hn, ?_, ?_⟩
  · rw [havg]
    exact fun γ hγ M => (hvalues γ (IsRegularSemisimple.isSemisimple D C hγ) M).2
  · rw [havg]
    exact fun P hP => (htrace P hP).2.2.2

end Langlands.Shimura.KottwitzReal
