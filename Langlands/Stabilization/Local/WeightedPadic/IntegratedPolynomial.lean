import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacter
import Langlands.Stabilization.Local.Schwartz.FourierSeries

/-! # A common finite block and smoothness for p-adic weighted traces -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis Spectral Schwartz

universe u v w r s t

variable {G : Type u} [Group G] [TopologicalSpace G]
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- The twisted action is polynomial in the imaginary parameter. On a compact set
of twisted points all the polynomials use a common finite set of frequencies. -/
def InducedAction.CompactPolynomial (P : InducedAction Λ G V) : Prop :=
  ∀ C : Set G, IsCompact C → ∃ A : Finset Λ, ∀ d ∈ C, ∃ T : Λ → Module.End ℂ V,
    ∀ z, (P.ρ z d).comp (P.origin z) = ∑ y ∈ A, phase y z • T y

/-- A block contains each given finite-dimensional space, with the index allowed
to depend on that space. -/
def CoversFinite {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {a : Submodule ℝ B} {I : Type t}
    (D : I → WeightBlock.{v,w,r,s} Λ V a) : Prop :=
  ∀ U : Submodule ℂ V, Module.Finite ℂ U → ∃ i, U ≤ LinearMap.range (D i).incl

/-- Polynomial integration, finite compression uniform in the twist, a scalar
rational formula for the weighted trace, and Fourier inversion. -/
def IntegratedPolynomialStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (P : InducedAction Λ G V) (dg : Measure G) [dg.IsHaarMeasure],
    FullLattice Λ → P.CompactPolynomial →
    (∀ C : Set G, IsCompact C → ∃ A : Finset Λ,
      ∀ f : SchwartzBruhat G, Function.support f ⊆ C →
        ∃ T : Λ → finiteRankEnd V, ∀ z,
          P.integrated dg z f = ∑ y ∈ A, phase y z • T y) ∧
    ∀ {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
      [FiniteDimensional ℝ B] {a : Submodule ℝ B} {I : Type t}
      (D : I → WeightBlock.{v,w,r,s} Λ V a),
      CoversFinite D → P.Factors dg D ∧
      ∀ W, HasBlockWeights D W → (∀ i z, (D i).den z ≠ 0) →
      ∀ f : SchwartzBruhat G,
        let J := fun z => P.weightedCharacter dg W z f
        (∃ (i : I) (N : Λ →₀ ℂ), ∀ z,
          J z = ((D i).den z)⁻¹ * (N.sum fun y c => phase y z * c)) ∧
        TorusSmooth J ∧
        ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
          let c := torusCoefficient σ J
          RapidlyDecreasing c ∧ (∀ z, Summable fun y => phase y z * c y) ∧
          ∀ z, series c z = J z

end Langlands.Stabilization.Local.WeightedPadic
