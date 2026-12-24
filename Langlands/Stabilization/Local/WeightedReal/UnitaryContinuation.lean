import Langlands.Stabilization.Local.WeightedReal.AxisRemovable
import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers

/-! # Continuation of unitary identifications and their rank-one transitions -/

noncomputable section

open Set Langlands.GMFamily Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- The adjacent transition identity imposed only at pairs of regular parameters. -/
def TransitionsOn {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (U : Set (StrongDual ℝ a)) : Prop :=
  ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
    ∀ x ∈ U, ∀ y ∈ U, x v = y v →
      (N T x).symm.trans (N S x) = (N T y).symm.trans (N S y)

/-- Unitarity and rank-one transitions extend from the regular imaginary points
of a meromorphic operator family with real root hyperplane poles. -/
def UnitaryContinuationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) {n : ℕ} (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ))
    {ι : Type z} (l : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ),
    (∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0) →
    (∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0) →
    ∀ D : Set (Fin n → ℂ), IsOpen D → Dense D → Dense (realSlice 0 ⁻¹' D) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (F : ∀ S, (Fin n → ℂ) → H →L[ℂ] K S) (M : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S),
      let j := realSlice 0 ∘ e
      let U := j ⁻¹' D
      (∀ S ∈ parabolics R a, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (F S) D ∧
        (∀ L : StrongDual ℂ (H →L[ℂ] K S),
          HasRootHyperplanePoles l univ (fun z => L (F S z)) D) ∧
        ∀ x ∈ U, F S (j x) = (M S x).toLinearIsometry.toContinuousLinearMap) →
      TransitionsOn R a M U →
      ∃ N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S, RankOneTransitions R a N ∧
        ∀ S ∈ parabolics R a, EqOn (N S) (M S) U ∧
          (∀ x, (N S x).toLinearIsometry.toContinuousLinearMap = axisExtension (F S) D (j x)) ∧
          (∀ z, AnalyticOnNhd ℝ (fun x => N S x z) univ)

end Langlands.Stabilization.Local.WeightedReal
