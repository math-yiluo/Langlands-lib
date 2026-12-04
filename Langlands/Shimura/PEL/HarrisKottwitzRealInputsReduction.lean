import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Shimura.PEL.HarrisKottwitzRealTestsReduction

/-! # The Harris real tests from the four harmonic-analytic inputs

The discrete-series packet, the existence of centrally covariant signed
pseudo-coefficients, Kottwitz's Lemma 3.1 for every such function and the summed
form of his Lemma 3.2 together imply `HarrisKottwitzRealTestsStatement`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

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
  [FiniteDimensional L W]

/-- The four harmonic-analytic inputs imply the Harris real test statement. -/
def HarrisKottwitzRealInputsReductionStatement : Prop :=
  HarrisKottwitzRealInputsStatement.{u,v,w,a,h} D C ρ →
    HarrisKottwitzRealTestsStatement.{u,v,w,a,h} D C ρ

theorem harrisKottwitzRealInputsReduction :
    HarrisKottwitzRealInputsReductionStatement.{u,v,w,a,h} D C ρ := by
  rintro ⟨hpacket, hexists, horbital, htrace⟩
  apply harrisKottwitzRealTestsReduction D C ρ
  intro hρ χ hχ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_normOne D.rationalInvolution
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨m, packet, hm, hdistinct, hmem, hexhaust⟩ := hpacket hρ χ hχ μ hμ
  choose f hcov hf using fun i => hexists hρ χ hχ μ hμ (packet i) (hmem i)
  exact ⟨m, packet, f, hm, hdistinct, hmem, hexhaust,
    fun i => ⟨hf i, horbital hρ χ hχ μ hμ (packet i) (f i) (hmem i) (hcov i) (hf i)⟩,
    htrace hρ χ hχ μ hμ m packet f hdistinct hmem hexhaust hcov hf⟩

end Langlands.Shimura.KottwitzReal
