import Langlands.Endoscopy.Weighted.LogIntegrals
import Langlands.Endoscopy.Weighted.UnitParabolic
import Mathlib.Algebra.MvPolynomial.Monad

/-! # From polynomial coordinates to the weighted deformation estimate -/

noncomputable section
open Filter Topology MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r

/-- One term in the local integral expansion. The parameter coordinates and
integration coordinates are distinct. The degree bound concerns only the latter. -/
structure LogChart (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F] (D : ℕ) where
  J : Type
  ι : Type
  Ω : Type
  κ : Type
  [fJ : Fintype J]
  [fi : Fintype ι]
  [fo : Fintype Ω]
  [fk : Fintype κ]
  μ : Measure (ι → F)
  [haar : μ.IsAddHaarMeasure]
  K : Set (ι → F)
  compact : IsCompact K
  φ : (ι → F) → ℂ
  measurable : Measurable φ
  bounded : ∃ B : ℝ, ∀ x ∈ K, ‖φ x‖ ≤ B
  absolute : Ω → Bool
  P : Ω → κ → MvPolynomial (J ⊕ ι) F
  degree : ∀ (b : J → F) ω k,
    (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ b) MvPolynomial.X) (P ω k)).totalDegree ≤ D

attribute [instance] LogChart.fJ LogChart.fi LogChart.fo LogChart.fk LogChart.haar

variable {F : Type r} [NontriviallyNormedField F] [MeasurableSpace F] {D : ℕ}

namespace LogChart
variable (L : LogChart F D)

def vector (b : L.J → F) (ω : L.Ω) (x : L.ι → F) : L.κ → F :=
  fun k => MvPolynomial.eval (Sum.elim b x) (L.P ω k)

def norms (b : L.J → F) (ω : L.Ω) (x : L.ι → F) : ℝ := ‖L.vector b ω x‖

/-- The compact set can contain witness points outside the support of the test. -/
def Nonvanishing (b : L.J → F) : Prop :=
  ∀ ω, ∃ y ∈ L.K, ∃ k, L.vector b ω y k ≠ 0

def value (b : L.J → F) : ℂ :=
  ∫ x in L.K, logIntegrand L.absolute L.φ (L.norms b) x ∂L.μ

end LogChart

/-- Uniform comparison with the hypotheses of the integral estimate. -/
def LogChartBoundsStatement : Prop :=
  ∀ (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] (D : ℕ) (L : LogChart F D) (b : L.J → F),
    L.Nonvanishing b → ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ (∀ x ∈ L.K, ‖L.φ x‖ ≤ B) ∧
      ∀ᶠ z in 𝓝 b, PolynomialMinorants L.K D c B (L.norms z) ∧
        ∀ x ∈ L.K, ∀ ω, L.norms b ω x = L.norms z ω x ∨
          (L.norms b ω x ≤ B * ‖z - b‖ ∧ L.norms z ω x ≤ B * ‖z - b‖)

/-- The exponent depends on the field and the degree only. -/
def LogChartEstimateStatement : Prop :=
  ∀ (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] (D : ℕ), ∃ e : ℝ, 0 < e ∧
    ∀ (L : LogChart F D) (b : L.J → F), L.Nonvanishing b →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 b,
        IntegrableOn (logIntegrand L.absolute L.φ (L.norms z)) L.K L.μ ∧
        ‖L.value b - L.value z‖ ≤ C * ‖z - b‖ ^ e

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {A : Tests.{u,v}}

/-- Parameter maps include the coordinates of the split torus and their inverses
when these satisfy the indicated bound for the chosen radius. -/
def chartFunctions (d : Torus F I → ℝ) (D : ℕ) : Set (Torus F I → ℂ) :=
  {f | ∃ (L : LogChart F D) (b : Torus F I → L.J → F),
    L.Nonvanishing (b 1) ∧ (∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 1, ‖b a - b 1‖ ≤ B * d a) ∧
    f = L.value ∘ b}

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- Reduction to a finite sum on the general position locus and the definition
of the unshifted integral by the limit on that locus. -/
def WeightedDescent.InCharts (W : WeightedDescent A S)
    (shift : Torus F I → Module.End ℂ (Dist A)) (d : Torus F I → ℝ) : Prop :=
  ∀ γ ∈ W.generators, ∀ h,
    (∃ D : ℕ, ∃ g ∈ Submodule.span ℂ (chartFunctions d D),
      GenericEq S (W.deformation shift γ h) g) ∧
    Tendsto (W.deformation shift γ h)
      (𝓝[{a | ∀ α ∈ S, eval α a ≠ 1}] (1 : Torus F I)) (𝓝 ((W.form h).r γ))

/-- A sufficient condition for the ordinary shift recursion using the actual
unit descent and the unshifted limit. -/
def ChartRealizationStatement : Prop :=
  ∀ (F : Type r) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (I : Type) [Fintype I] (S : Finset (I → ℤ)) (d : Torus F I → ℝ),
    IsRadius d → SeparatesConstants F S →
    ∀ (A : Tests.{u,v}) (W : WeightedDescent A S)
      (shift : Torus F I → Module.End ℂ (Dist A)),
      W.ParabolicRows → W.InCharts shift d →
      (∀ a, ∀ γ ∈ W.generators, shift a γ ∈ W.space) →
      W.Realizes (W.form W.top) shift d

def LogChartsStatement : Prop :=
  LogChartBoundsStatement.{r} ∧ LogChartEstimateStatement.{r} ∧ ChartRealizationStatement.{u,v,r}

end Langlands.Endoscopy.Weighted.Unramified
