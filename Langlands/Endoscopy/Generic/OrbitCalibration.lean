import Langlands.Endoscopy.Generic.PrincipalAdjoint

/-! # Comparing compatible orbital measures on one test -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction
open scoped NNReal

universe g y

/-- For points related by an equivariant injection and a translation, a single
nonvanishing orbital test detects exact transport of the stabilizer measures. -/
def OrbitCalibrationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (A B : OrbitTerm μ Y) (c : G ≃ₜ* G) (h : G) (E : Y → Y),
    μ.map c = μ → Function.Injective E → (∀ j : G, E (j • A.x) = c j • E A.x) →
    E A.x = h⁻¹ • B.x →
    ∃ d : ℝ≥0, d ≠ 0 ∧ ∀ f g : SchwartzBruhat Y,
      (∀ y ∈ orbit G A.x, f y = g (E y)) →
      A.integral f = (d : ℂ) * B.integral g ∧
      (B.integral g ≠ 0 → (OrbitTransport A B c h ↔ A.integral f = B.integral g))

end Langlands.Endoscopy.Generic
