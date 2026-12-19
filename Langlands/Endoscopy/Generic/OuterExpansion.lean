import Langlands.Endoscopy.Tempered.RegularCoefficientStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement

/-! # Averaging a local character expansion on the connected subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Filter

universe g i v y o k

section
variable {G : Type g} [Group G] [TopologicalSpace G] {I : Type i}
    {Y : Type y} [TopologicalSpace Y] {O : Type o}
    (A : Expansion.{g,i,y,o,k} G I Y O) (c : G ≃ₜ* G)
    (τ : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y)

/-- Average the group chart and the lower orbital distributions.
Keep the regular orbital distributions and all coefficients. -/
def averagedExpansion : Expansion.{g,i,y,o,k} G I Y O :=
  { A with
    chart := fun n x => outerAverage c (A.chart n x)
    lower := fun b => (2 : ℂ)⁻¹ • (A.lower b + (A.lower b).comp τ) }

/-- Equivariance of the contracting charts and Fourier transform, with
invariance of each regular orbital distribution. -/
def OuterCompatible : Prop :=
  (∀ x, ∀ᶠ n in atTop, A.chart n (τ x) =
    Hecke.TestFunction.pullback c.symm.toHomeomorph (A.chart n x)) ∧
  (∀ x, A.fourier (τ x) = τ (A.fourier x)) ∧
  ∀ r x, A.regular r (τ x) = A.regular r x
end

/-- Averaging preserves the regular coefficients. For an involution
the resulting chart takes values in the fixed space of the average. -/
def OuterExpansionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type i} [Fintype I] (π : CharacterFamily.{g,i,v} G I)
    {Y : Type y} [TopologicalSpace Y] {O : Type o} [Fintype O]
    (A : Expansion.{g,i,y,o,k} G I Y O) (c : G ≃ₜ* G)
    (τ : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y),
    Expands μ π A → OuterCompatible A c τ →
      Expands μ π (averagedExpansion A c τ) ∧
      (Function.Involutive c → ∀ f, outerAverage c (outerAverage c f) = outerAverage c f)

end Langlands.Endoscopy.Generic
