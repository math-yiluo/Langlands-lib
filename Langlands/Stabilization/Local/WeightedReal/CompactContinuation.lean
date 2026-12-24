import Langlands.Stabilization.Local.WeightedReal.UnitaryContinuation
import Langlands.Stabilization.Local.WeightedReal.KTypeTrace

/-! # Continuation of unitary intertwining operators through their compact types -/

noncomputable section

open Set Langlands Langlands.Archimedean Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.IsotypicBlockTrace Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- Unitary operators commuting with a fixed compact action on the regular
set. Holomorphic continuation with root poles on the finite blocks suffices
for strong continuation and the projection law also at singular parameters. -/
def CompactContinuationStatement : Prop :=
  ∀ {K : Type u} [Group K] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (τ : Representation ℂ K V),
    let F := (FiniteVectors.subrepresentation τ).toSubmodule
    let ρ := FiniteVectors.representation τ
    Dense (F : Set V) → ∀ [IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule],
    let I := KFiniteDual.Block ρ
    let p := fun i : I => KFiniteDual.proj i
    IsBlockFamily ρ p → ∀ ℓ : ∀ i, V →L[ℂ] (p i).range,
      (∀ i (v : F), (ℓ i v).val = p i v) →
    ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E) {n : ℕ} (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ))
      {ι : Type z} (l : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0) →
      (∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0) →
    ∀ D : Set (Fin n → ℂ), IsOpen D → Dense D → Dense (realSlice 0 ⁻¹' D) →
    ∀ (T : Finset E → StrongDual ℝ a → V ≃ₗᵢ[ℂ] V)
      (G : ∀ i, Finset E → (Fin n → ℂ) → (p i).range →L[ℂ] (p i).range),
      let j := realSlice 0 ∘ e
      let U := j ⁻¹' D
      (∀ S ∈ parabolics Φ a, ∀ x ∈ U, ∀ k v, T S x (τ k v) = τ k (T S x v)) →
      TransitionsOn (K := fun _ => V) Φ a T U →
      (∀ i, ∀ S ∈ parabolics Φ a, IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) (G i S) D ∧
        (∀ L : StrongDual ℂ ((p i).range →L[ℂ] (p i).range),
          HasRootHyperplanePoles l univ (fun z => L (G i S z)) D) ∧
        ∀ x ∈ U, ∀ v : (p i).range, G i S (j x) v = ℓ i (T S x v.val.val)) →
      ∃ (N : ∀ i, Finset E → StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] (p i).range)
        (W : Finset E → StrongDual ℝ a → V ≃ₗᵢ[ℂ] V),
        (∀ i, RankOneTransitions (H := ↥(p i).range) (K := fun _ => ↥(p i).range) Φ a (N i)) ∧
        ∀ S ∈ parabolics Φ a,
          EqOn (W S) (T S) U ∧
          (∀ v, Continuous (fun x => W S x v) ∧ Continuous (fun x => (W S x).symm v)) ∧
          (∀ v : F, AnalyticOnNhd ℝ (fun x => W S x v) univ) ∧
          ∀ i, (∀ v, AnalyticOnNhd ℝ (fun x => N i S x v) univ) ∧
            (∀ x v, ℓ i (W S x v) = N i S x (ℓ i v)) ∧
            (∀ x v, ℓ i ((W S x).symm v) = (N i S x).symm (ℓ i v)) ∧
            ∀ x (v : (p i).range), (N i S x v).val.val = W S x v.val.val

end Langlands.Stabilization.Local.WeightedReal
