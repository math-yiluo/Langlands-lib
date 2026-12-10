import Langlands.Shimura.PEL.HarrisKottwitzCentreProjectionOnLocus

/-! # Central projection for arbitrary coefficient spaces -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory MeasureTheory.Measure

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- In the range of the two Kottwitz real test identities, there is a test
covariant under the whole real centre with the same stable orbital formula and
Euler–Poincaré trace formula. -/
theorem exists_centrallyCovariant_with_stableOrbitalValues_and_traces
    [Module.Finite ℚ A] [FiniteDimensional L W] {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] (f : TestFunction σ χ) (N : ℕ)
    (hstable : HasStableOrbitalValues D C ρ μ f.toFun)
    (htrace : ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.HasTrace μ f.toFun (eulerPoincare D C ρ P / (N : ℂ))) :
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧
      HasStableOrbitalValues D C ρ μ f'.toFun ∧
      ∀ P : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.HasTrace μ f'.toFun (eulerPoincare D C ρ P / (N : ℂ)) := by
  obtain ⟨f', hcov, hvalues, htraces⟩ :=
    exists_centrallyCovariant_with_stableOrbitalValuesAt_and_traces D C ρ hχ μ f N
      (fun z _ hγ => isSemisimple_centreNormOne_mul D C z hγ)
      (fun γ hγ M => (hstable γ hγ M).2) htrace
  exact ⟨f', hcov, hasStableOrbitalValues_of_hasStableOrbitalValuesAt D C ρ f' hvalues, htraces⟩

end Langlands.Shimura.KottwitzReal
