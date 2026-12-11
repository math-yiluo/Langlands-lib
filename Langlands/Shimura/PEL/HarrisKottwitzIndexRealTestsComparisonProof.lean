import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsComparisonStatement
import Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction
import Langlands.Shimura.PEL.HarrisKottwitzPacketAverage

/-! # Proof of the comparison of the packet and index real tests -/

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
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Use one signed member function and the average at each Haar measure. -/
theorem harrisKottwitzIndexRealTestsComparison :
    HarrisKottwitzIndexRealTestsComparisonStatement.{u,v,w,a,h} D C ρ := by
  intro hReal hFactor hρ hn
  have : Module.Finite ℚ A := D.finite_rat
  obtain ⟨-, -, χ, hχ, hμall⟩ := hReal hρ
  refine ⟨χ, hχ, fun μ hμ => ?_⟩
  obtain ⟨hstableMeasures, m, packet, f, hm, hpair, hmem, hexhaust, hf, hSO, htrace⟩ := hμall μ hμ
  let k : Fin m := ⟨0, hm⟩
  let f₂ : TestFunction σ χ := TestFunction.linearCombination (fun _ : Fin m => (m : ℂ)⁻¹) f
  have havg : f₂.toFun = packetAverage D f := by
    funext g
    simp only [f₂, TestFunction.linearCombination_apply, packetAverage, Finset.mul_sum]
  have hN := hFactor hn hρ μ hμ χ m packet hχ hpair hmem hexhaust
  refine ⟨hstableMeasures, f k, f₂, (hf k).2, havg ▸ hSO, fun P hP => ?_⟩
  refine ⟨?_, ((hf k).1.2 P hP).2, (htrace P hP).1, ?_⟩
  · intro hnd
    refine ⟨((hf k).1.2 P hP).1 hnd, ?_⟩
    rw [havg]
    simpa only [Finset.sum_const_zero, mul_zero] using
      hasTrace_packetAverage D C P μ f (fun _ => 0) (fun i => ((hf i).1.2 P hP).1 hnd)
  · simpa only [havg, hN] using (htrace P hP).2

end Langlands.Shimura.KottwitzReal
