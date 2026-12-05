import Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs

/-! # Traces of the Harris similitude group in analytic families of tempered traces

The expansion of the trace of an irreducible representation with central character
`χ⁻¹` as an integral combination of values of entire families of traces, each of
which is, at the imaginary values of its parameter, the sum of the traces of finitely
many tempered representations with central character `χ⁻¹`. For the real points of
the Harris similitude group this is the representation-theoretic part of the
argument of Clozel–Delorme (1990, §§5.1–5.2) and Kottwitz (1992, p. 657): the
expansion of irreducible characters in characters of basic representations
`π_{δ,ν}` induced from cuspidal parabolic subgroups, whose traces are entire in `ν`.
The file states the proposition and does not prove it. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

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

/-- Expansion of traces in analytic families that are tempered on imaginary
parameters. For every representation `P` with central character `χ⁻¹` there are
finitely many families `t j`, each a function of a centrally covariant test function
`f` and of a parameter `ν' ∈ ℂ^{k j}`, integers `a j` and parameters `ν j` such that:
every trace `c` of `f` on `P` is `∑ j, a j * t j f (ν j)`; each `t j f` is entire; and
at every imaginary parameter `i y` (`y ∈ ℝ^{k j}`) there are finitely many tempered
representations with central character `χ⁻¹` on which every centrally covariant `f`
has traces adding up to `t j f (i y)`. In the sources `t j f ν'` is the trace of
`f` on the basic representation `π_{δ_j, ν_χ + ν'}`. -/
def HarrisAnalyticTraceExpansionStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∃ (m : ℕ) (k : Fin m → ℕ) (a : Fin m → ℤ)
      (t : (j : Fin m) → TestFunction σ χ → (Fin (k j) → ℂ) → ℂ)
      (ν : (j : Fin m) → Fin (k j) → ℂ),
      (∀ f : TestFunction σ χ, IsCentrallyCovariant D f →
        ∀ c : ℂ, P.HasTrace μ f.toFun c → c = ∑ j, (a j : ℂ) * t j f (ν j)) ∧
      (∀ (j : Fin m) (f : TestFunction σ χ), IsCentrallyCovariant D f →
        Differentiable ℂ (t j f)) ∧
      ∀ (j : Fin m) (y : Fin (k j) → ℝ),
        ∃ (r : ℕ) (Q : Fin r → RealRepresentation.{u,v,w,h} D C),
          (∀ i, HasCentralCharacter σ (Q i).linearAction χ⁻¹ ∧ (Q i).IsTempered μ) ∧
          ∀ f : TestFunction σ χ, IsCentrallyCovariant D f →
            ∃ b : Fin r → ℂ, (∀ i, (Q i).HasTrace μ f.toFun (b i)) ∧
              t j f (fun l => Complex.I * (y l : ℂ)) = ∑ i, b i

end Langlands.Shimura.KottwitzReal
