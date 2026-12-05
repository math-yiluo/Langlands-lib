import Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.Analysis.SeveralComplex.RealSliceIdentity

/-! # Tempered traces determine traces, from the analytic expansion of traces

The expansion of every trace in entire families of traces that are sums of tempered
traces at imaginary parameters, `HarrisAnalyticTraceExpansionStatement`, implies
`HarrisTemperedTraceDeterminationStatement`: a centrally covariant test function with
trace `0` on every tempered representation with central character `χ⁻¹` has every
trace `0` on every representation with that central character. Each family vanishes
at the imaginary parameters, hence everywhere by the identity theorem on the totally
real slice `iℝ^k` of `ℂ^k`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

/-- An entire function on `ℂ^k` that vanishes at every purely imaginary point
vanishes everywhere. -/
theorem eq_zero_of_differentiable_of_imaginary {k : ℕ} {T : (Fin k → ℂ) → ℂ}
    (hT : Differentiable ℂ T) (h : ∀ y : Fin k → ℝ, T (fun l => Complex.I * (y l : ℂ)) = 0)
    (z : Fin k → ℂ) : T z = 0 := by
  have hslice : ∀ x : Fin k → ℝ, ‖x‖ < 1 →
      T (Langlands.Analysis.SeveralComplex.realSlice 0 x) = 0 := by
    intro x _
    have hx : Langlands.Analysis.SeveralComplex.realSlice 0 x =
        fun l => Complex.I * (x l : ℂ) := by
      funext l
      simp [Langlands.Analysis.SeveralComplex.realSlice_apply]
    rw [hx]
    exact h x
  have hball : z ∈ Metric.ball (0 : Fin k → ℂ) (‖z‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  exact Langlands.Analysis.SeveralComplex.eqOn_zero_of_realSlice hT.differentiableOn
    one_pos hslice hball

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The analytic expansion of traces implies that tempered traces determine traces. -/
def HarrisTemperedTraceDeterminationReductionStatement : Prop :=
  HarrisAnalyticTraceExpansionStatement.{u,v,w,h} D C →
    HarrisTemperedTraceDeterminationStatement.{u,v,w,h} D C

theorem harrisTemperedTraceDeterminationReduction :
    HarrisTemperedTraceDeterminationReductionStatement.{u,v,w,h} D C := by
  intro hexp χ μ hμ f hf htemp P hP c hc
  obtain ⟨m, k, a, t, ν, hsum, hent, himag⟩ := hexp χ μ hμ P hP
  rw [hsum f hf c hc]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hzero : ∀ y : Fin (k j) → ℝ, t j f (fun l => Complex.I * (y l : ℂ)) = 0 := by
    intro y
    obtain ⟨r, Q, hQ, hb⟩ := himag j y
    obtain ⟨b, hbQ, hbsum⟩ := hb f hf
    rw [hbsum]
    exact Finset.sum_eq_zero fun i _ =>
      RealRepresentation.hasTrace_unique (hbQ i) (htemp (Q i) (hQ i).1 (hQ i).2)
  rw [eq_zero_of_differentiable_of_imaginary (hent j f hf) hzero (ν j), mul_zero]

end Langlands.Shimura.KottwitzReal
